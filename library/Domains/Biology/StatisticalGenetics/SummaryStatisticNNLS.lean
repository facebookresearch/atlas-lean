/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr

/-!
# Summary-statistic nonnegative least squares

Under exact in-sample moment identities, the tuning design and its summary statistics yield the
same restricted solves and minimizers. Each nonterminal outer Lawson–Hanson iteration strictly
lowers the quadratic. Since each outer iterate solves one of finitely many principal systems,
every run terminates.

## References

* [L. Xu et al., *MIXPRS enables multi-population and multi-method polygenic risk scores using
  summary statistics* (Methods, Steps 2–3 and Algorithm 1)][xu2026mixprs].
* [C. L. Lawson and R. J. Hanson, *Solving Least Squares Problems*][lawsonHanson1995].
-/

namespace WantedExt.Biology.SummaryStatisticNNLSWanted

open Matrix
open scoped BigOperators

@[expose] public section

structure ActiveState (r : ℕ) where
  weights : Fin r → ℝ
  active : Finset (Fin r)
  solving : Bool

noncomputable def quadratic {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b w : Fin r → ℝ) : ℝ :=
  w ⬝ᵥ (H *ᵥ w) - 2 * (w ⬝ᵥ b)

def feasible (r : ℕ) : Set (Fin r → ℝ) := {w | ∀ j, 0 ≤ w j}

noncomputable def restrictedWeights {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (A : Finset (Fin r)) : Fin r → ℝ := by
  classical
  let z := (H.submatrix (fun j : A => j.val) (fun j : A => j.val))⁻¹ *ᵥ
    (fun j : A => b j.val)
  exact fun j => if hj : j ∈ A then z ⟨j, hj⟩ else 0

noncomputable def terminal {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (s : ActiveState r) : Prop :=
  s.solving = false ∧ ∀ j, j ∉ s.active → (b - H *ᵥ s.weights) j ≤ 0

noncomputable def lawsonHansonStep {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (s t : ActiveState r) : Prop := by
  classical
  let g := b - H *ᵥ s.weights
  let z := restrictedWeights H b s.active
  exact
    if s.solving = false then
      ((∀ j, j ∉ s.active → g j ≤ 0) ∧ t = s) ∨
      (∃ j, j ∉ s.active ∧ 0 < g j ∧
        (∀ k, k ∉ s.active → g k ≤ g j) ∧
        t = ⟨s.weights, insert j s.active, true⟩)
    else
      ((∀ j ∈ s.active, 0 < z j) ∧ t = ⟨z, s.active, false⟩) ∨
      (∃ j ∈ s.active, z j ≤ 0 ∧
        let α := s.weights j / (s.weights j - z j)
        (∀ k ∈ s.active, z k ≤ 0 →
          α ≤ s.weights k / (s.weights k - z k)) ∧
        let w := s.weights + α • (z - s.weights)
        t = ⟨w, s.active.filter (fun k => 0 < w k), true⟩)

noncomputable def lawsonHansonRun {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (run : ℕ → ActiveState r) : Prop :=
  run 0 = ⟨0, ∅, false⟩ ∧ ∀ t, lawsonHansonStep H b (run t) (run (t + 1))

noncomputable def tuningLoss {n m r : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (w : Fin r → ℝ) : ℝ :=
  ∑ i, (y i - ((X * P) *ᵥ w) i) ^ 2

noncomputable def averageWeights {r : ℕ} (w : Fin 4 → Fin r → ℝ) : Fin r → ℝ :=
  (1 / 4 : ℝ) • ∑ s, w s

noncomputable def ensembleCoefficients {mfull r : ℕ}
    (Pfull : Matrix (Fin mfull) (Fin r) ℝ) (w : Fin 4 → Fin r → ℝ) : Fin mfull → ℝ :=
  Pfull *ᵥ averageWeights w

end

variable {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} {b w : Fin r → ℝ} {A : Finset (Fin r)}

-- On active coordinates the zero-extended restricted solution solves the principal system.
private lemma restricted_off {j : Fin r} (hj : j ∉ A) : restrictedWeights H b A j = 0 := by
  simp [restrictedWeights, hj]

private lemma restricted_on (hH : H.PosDef) {j : Fin r} (hj : j ∈ A) :
    (H *ᵥ restrictedWeights H b A) j = b j := by
  classical
  let M : Matrix A A ℝ := H.submatrix (↑) (↑)
  let v : A → ℝ := fun i ↦ b i
  have hM : M.PosDef := hH.submatrix Subtype.val_injective
  have eqn : M *ᵥ (M⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp hM.isUnit), one_mulVec]
  calc
    _ = ∑ i ∈ A, H j i * restrictedWeights H b A i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      rw [restricted_off hi, mul_zero]
    _ = ∑ i : A, H j i * (M⁻¹ *ᵥ v) i := by
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [restrictedWeights, i.property, M, v]
    _ = _ := congrFun eqn ⟨j, hj⟩

private lemma curvature (hH : H.PosDef) {u : Fin r → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (H *ᵥ u) := by simpa using hH.dotProduct_mulVec_pos hu

private lemma quadratic_add (hH : H.PosDef) (u : Fin r → ℝ) :
    quadratic H b (w + u) = quadratic H b w + u ⬝ᵥ (H *ᵥ u) - 2 * (u ⬝ᵥ (b - H *ᵥ w)) := by
  have hsym : w ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (H *ᵥ w) := by
    simpa using hH.isHermitian.star_dotProduct_mulVec_comm w u
  simp only [quadratic, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_sub, hsym]
  ring

-- On the active coordinates, the restricted search direction solves H d = b - H w.
private lemma direction_eq (hH : H.PosDef) {u : Fin r → ℝ} (hu : ∀ k ∉ A, u k = 0) :
    u ⬝ᵥ (H *ᵥ (restrictedWeights H b A - w)) = u ⬝ᵥ (b - H *ᵥ w) := by
  rw [mulVec_sub]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp [Pi.sub_apply, restricted_on hH hi]
  · simp [hu i hi]

-- The entering coordinate of the enlarged solve is positive, even in a tied pivot.
private lemma entering_pos (hH : H.PosDef) (hw : w = restrictedWeights H b A)
    {j : Fin r} (hj : j ∉ A) (hg : 0 < (b - H *ᵥ w) j) :
    0 < restrictedWeights H b (insert j A) j := by
  let z := restrictedWeights H b (insert j A)
  let d := z - w
  have hwj : w j = 0 := hw ▸ restricted_off hj
  have hdiff : d ≠ 0 := by
    intro hd
    have hzw : z = w := sub_eq_zero.mp hd
    have hz : (H *ᵥ z) j = b j := restricted_on hH (Finset.mem_insert_self ..)
    rw [hzw] at hz
    simp [Pi.sub_apply, hz] at hg
  have hsupp : ∀ k ∉ insert j A, d k = 0 := by
    intro k hk
    simp [d, z, hw, restricted_off hk, restricted_off (fun h ↦ hk (Finset.mem_insert_of_mem h))]
  have hdot := (curvature hH hdiff).trans_eq (direction_eq hH hsupp (w := w))
  have honly : d ⬝ᵥ (b - H *ᵥ w) = d j * (b - H *ᵥ w) j := by
    apply Fintype.sum_eq_single j
    intro k hkj
    by_cases hk : k ∈ A
    · simp [hw, Pi.sub_apply, restricted_on hH hk]
    · simp [hsupp k (by simpa [hkj] using hk)]
  rw [honly] at hdot
  have := pos_of_mul_pos_left hdot hg.le
  simpa [d, hwj] using this

private lemma trial_descent (hH : H.PosDef) (hw : ∀ k ∉ A, w k = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    let z := restrictedWeights H b A
    let v := w + a • (z - w)
    quadratic H b v ≤ quadratic H b w ∧ (z ≠ w → quadratic H b v < quadratic H b w) := by
  dsimp only
  let d := restrictedWeights H b A - w
  have hdir := direction_eq (A := A) (H := H) (b := b) (w := w) (u := d) hH
    (fun k hk ↦ by simp [d, restricted_off hk, hw k hk])
  change quadratic H b (w + a • d) ≤ _ ∧ (_ → quadratic H b (w + a • d) < _)
  by_cases h : restrictedWeights H b A = w
  · simp [d, h]
  have hc := curvature hH (show d ≠ 0 from sub_ne_zero.mpr h)
  have hpos := mul_pos (mul_pos ha (show 0 < 2 - a by linarith)) hc
  rw [quadratic_add hH]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hdir]
  constructor <;> intros <;> nlinarith

-- In the inner phase a newly inserted coordinate may still have weight zero. Such a
-- coordinate has positive restricted weight, so every candidate ratio has positive denominator.
private structure Valid (H : Matrix (Fin r) (Fin r) ℝ) (b : Fin r → ℝ)
    (s : ActiveState r) : Prop where
  nonneg : s.weights ∈ feasible r
  off : ∀ k ∉ s.active, s.weights k = 0
  outer : s.solving = false → s.weights = restrictedWeights H b s.active ∧
    ∀ k ∈ s.active, 0 < s.weights k
  inner : s.solving = true → ∀ k ∈ s.active, restrictedWeights H b s.active k ≤ 0 → 0 < s.weights k

private lemma boundary_step {z : Fin r → ℝ} (hn : w ∈ feasible r)
    (hw : ∀ k ∉ A, w k = 0) (hz : ∀ k ∉ A, z k = 0)
    (hp : ∀ k ∈ A, z k ≤ 0 → 0 < w k) {j : Fin r} (hj : j ∈ A) (hjz : z j ≤ 0)
    (hmin : ∀ k ∈ A, z k ≤ 0 → w j / (w j - z j) ≤ w k / (w k - z k)) :
    let a := w j / (w j - z j)
    let v := w + a • (z - w)
    let B := A.filter (fun k ↦ 0 < v k)
    0 < a ∧ a ≤ 1 ∧ v ∈ feasible r ∧ (∀ k ∉ B, v k = 0) ∧ B.card < A.card := by
  dsimp only
  let a := w j / (w j - z j)
  let v := w + a • (z - w)
  have hd : 0 < w j - z j := sub_pos.mpr (hjz.trans_lt (hp j hj hjz))
  have ha : 0 < a := div_pos (hp j hj hjz) hd
  have ha' : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hoff (k) (hk : k ∉ A) : v k = 0 := by simp [v, hw k hk, hz k hk]
  have hv : v ∈ feasible r := by
    intro k
    by_cases hk : k ∈ A
    · change 0 ≤ w k + a * (z k - w k)
      by_cases hzk : z k ≤ 0
      · have hdk := sub_pos.mpr (hzk.trans_lt (hp k hk hzk))
        have hratio : a * (w k - z k) ≤ w k := (le_div_iff₀ hdk).mp (hmin k hk hzk)
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr ha') (hn k), mul_nonneg ha.le (le_of_not_ge hzk)]
    · exact (hoff k hk).ge
  have hzj : v j = 0 := by
    change w j + a * (z j - w j) = 0
    have h := div_mul_cancel₀ (w j) hd.ne'
    dsimp only [a]
    linarith
  refine ⟨ha, ha', hv, ?_, Finset.card_lt_card ?_⟩
  · intro k hk
    by_cases h : k ∈ A
    · exact le_antisymm (le_of_not_gt fun hpos ↦ hk (Finset.mem_filter.mpr ⟨h, hpos⟩)) (hv k)
    · exact hoff k h
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset .., fun heq ↦ ?_⟩
    have : j ∈ A.filter (fun k ↦ 0 < v k) := heq.symm ▸ hj
    simpa [hzj] using (Finset.mem_filter.mp this).2

private lemma outer_step (hH : H.PosDef) {s t : ActiveState r} (hs : Valid H b s)
    (ho : s.solving = false) (hst : lawsonHansonStep H b s t) :
    (terminal H b s ∧ t = s) ∨
      (Valid H b t ∧ t.solving = true ∧ t.weights = s.weights ∧
        restrictedWeights H b t.active ≠ t.weights ∧ ¬ terminal H b s) := by
  classical
  simp only [lawsonHansonStep, ho, ite_true] at hst
  rcases hst with ⟨ht, rfl⟩ | ⟨j, hj, hg, _, rfl⟩
  · exact Or.inl ⟨⟨ho, ht⟩, rfl⟩
  · have hp := entering_pos hH (hs.outer ho).1 hj hg
    refine Or.inr ⟨⟨hs.nonneg, ?_, by simp, ?_⟩, rfl, rfl, ?_, fun ht ↦ ?_⟩
    · exact fun k hk ↦ hs.off k (fun h ↦ hk (Finset.mem_insert_of_mem h))
    · intro _ k hk hbad
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (hp.not_ge hbad).elim
      · exact (hs.outer ho).2 k hk
    · intro heq
      rw [congrFun heq j, hs.off j hj] at hp
      exact lt_irrefl _ hp
    · exact hg.not_ge (ht.2 j hj)

private lemma inner_step (hH : H.PosDef) {s t : ActiveState r} (hs : Valid H b s)
    (hi : s.solving = true) (hst : lawsonHansonStep H b s t) :
    Valid H b t ∧ quadratic H b t.weights ≤ quadratic H b s.weights ∧
      (restrictedWeights H b s.active ≠ s.weights →
        quadratic H b t.weights < quadratic H b s.weights) ∧
      (t.solving = true → t.active.card < s.active.card) := by
  classical
  simp only [lawsonHansonStep, hi, Bool.true_eq_false, ite_false] at hst
  let z := restrictedWeights H b s.active
  rcases hst with ⟨hp, rfl⟩ | ⟨j, hj, hjz, hmin, rfl⟩
  · have hdesc := trial_descent hH hs.off (b := b) zero_lt_one (le_refl (1 : ℝ))
    simp only [one_smul, add_sub_cancel] at hdesc
    refine ⟨⟨?_, fun _ ↦ restricted_off, fun _ ↦ ⟨rfl, hp⟩, by simp⟩, hdesc.1, hdesc.2, by simp⟩
    intro k
    by_cases hk : k ∈ s.active
    · exact (hp k hk).le
    · exact (restricted_off hk).ge
  · obtain ⟨ha, ha', hv, hoff, hcard⟩ :=
      boundary_step hs.nonneg hs.off (z := z) (fun _ ↦ restricted_off) (hs.inner hi) hj hjz hmin
    have hdesc := trial_descent hH hs.off (b := b) ha ha'
    exact ⟨⟨hv, hoff, by simp, fun _ _ hk _ ↦ (Finset.mem_filter.mp hk).2⟩,
      hdesc.1, hdesc.2, fun _ ↦ hcard⟩

private lemma exists_step (hr : 0 < r) (H : Matrix (Fin r) (Fin r) ℝ) (b : Fin r → ℝ)
    (s : ActiveState r) :
    ∃ t, lawsonHansonStep H b s t := by
  classical
  let g := b - H *ᵥ s.weights
  let z := restrictedWeights H b s.active
  by_cases ho : s.solving = false
  · simp only [lawsonHansonStep, ho, ite_true]
    -- Active indices are ineligible; masking their scores by zero preserves every positive maximum.
    let score (j : Fin r) := if j ∈ s.active then 0 else g j
    obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image score ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    by_cases h : 0 < score j
    · have hj : j ∉ s.active := fun hj ↦ by simp [score, hj] at h
      refine ⟨_, Or.inr ⟨j, hj, by simpa only [score, ite_eq_right hj] using h, fun k hk ↦ ?_, rfl⟩⟩
      simpa only [score, ite_eq_right hk, ite_eq_right hj] using hmax k (Finset.mem_univ k)
    · refine ⟨s, Or.inl ⟨fun k hk ↦ ?_, rfl⟩⟩
      simpa only [score, ite_eq_right hk] using (hmax k (Finset.mem_univ k)).trans (le_of_not_gt h)
  · simp only [lawsonHansonStep, ho]
    by_cases h : ∀ j ∈ s.active, 0 < z j
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    push Not at h
    obtain ⟨i, hi, hz⟩ := h
    let B := s.active.filter (fun k ↦ z k ≤ 0)
    obtain ⟨j, hj, hmin⟩ := B.exists_min_image (fun k ↦ s.weights k / (s.weights k - z k))
      ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩⟩
    exact ⟨_, Or.inr ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2,
      fun k hk hzk ↦ hmin k (Finset.mem_filter.mpr ⟨hk, hzk⟩), rfl⟩⟩

private lemma exists_run (hr : 0 < r) (H : Matrix (Fin r) (Fin r) ℝ) (b : Fin r → ℝ) :
    ∃ run, lawsonHansonRun H b run := by
  choose next hnext using exists_step hr H b
  let run : ℕ → ActiveState r := Nat.rec ⟨0, ∅, false⟩ (fun _ s ↦ next s)
  exact ⟨run, rfl, fun t ↦ hnext (run t)⟩

variable {run : ℕ → ActiveState r}

private lemma valid_run (hH : H.PosDef) (hrun : lawsonHansonRun H b run) (t : ℕ) :
    Valid H b (run t) := by
  induction t with
  | zero =>
    rw [hrun.1]
    exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl,
      fun _ ↦ ⟨funext fun _ ↦ (restricted_off (Finset.notMem_empty _)).symm, by simp⟩, by simp⟩
  | succ n ih =>
    cases h : (run n).solving with
    | false =>
      rcases outer_step hH ih h (hrun.2 n) with ⟨_, heq⟩ | ⟨hv, _⟩
      · exact heq ▸ ih
      · exact hv
    | true => exact (inner_step hH ih h (hrun.2 n)).1

-- Each boundary step removes at least one active coordinate.
private lemma reaches_outer (hH : H.PosDef) (hrun : lawsonHansonRun H b run) (t : ℕ) :
    ∃ u, (run u).solving = false ∧
      quadratic H b (run u).weights ≤ quadratic H b (run t).weights := by
  cases hs : (run t).solving with
  | false => exact ⟨t, hs, le_rfl⟩
  | true =>
    obtain ⟨_, hle, _, hcard⟩ := inner_step hH (valid_run hH hrun t) hs (hrun.2 t)
    cases ht : (run (t + 1)).solving with
    | false => exact ⟨t + 1, ht, hle⟩
    | true =>
      have hc := hcard ht
      obtain ⟨u, hu, hq⟩ := reaches_outer hH hrun (t + 1)
      exact ⟨u, hu, hq.trans hle⟩
termination_by (run t).active.card

-- Among the active sets actually visited in the outer phase, take one of least objective.
-- A positive pivot would produce a strictly better outer iterate, contradicting this choice.
private lemma reaches_terminal (hH : H.PosDef) (hrun : lawsonHansonRun H b run) :
    ∃ T, terminal H b (run T) ∧ ∀ t, T ≤ t → run t = run T := by
  classical
  let seen : Finset (Finset (Fin r)) := Finset.univ.filter fun A ↦
    ∃ t, (run t).solving = false ∧ (run t).active = A
  have mem (t : ℕ) (ht : (run t).solving = false) : (run t).active ∈ seen :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, rfl⟩
  obtain ⟨A, hA, hmin⟩ := seen.exists_min_image (fun A ↦ quadratic H b (restrictedWeights H b A))
    ⟨_, mem 0 (by rw [hrun.1])⟩
  obtain ⟨T, hT, rfl⟩ := (Finset.mem_filter.mp hA).2
  have hleast (u) (hu : (run u).solving = false) :
      quadratic H b (run T).weights ≤ quadratic H b (run u).weights := by
    rw [((valid_run hH hrun T).outer hT).1, ((valid_run hH hrun u).outer hu).1]
    exact hmin _ (mem u hu)
  have hterm : terminal H b (run T) := by
    rcases outer_step hH (valid_run hH hrun T) hT (hrun.2 T) with ⟨ht, _⟩ | ⟨hv, hi, hw, hne, _⟩
    · exact ht
    · have hlt := (inner_step hH hv hi (hrun.2 (T + 1))).2.2.1 hne
      obtain ⟨u, hu, hle⟩ := reaches_outer hH hrun (T + 1 + 1)
      rw [hw] at hlt
      exact ((hle.trans_lt hlt).not_ge (hleast u hu)).elim
  refine ⟨T, hterm, fun t ht ↦ ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    have hs := hrun.2 t
    rw [ih] at hs
    rcases outer_step hH (valid_run hH hrun T) hT hs with ⟨_, heq⟩ | ⟨_, _, _, _, hn⟩
    · exact heq
    · exact (hn hterm).elim

-- The terminal gradient vanishes on the active set and is nonpositive elsewhere.
private lemma terminal_strict (hH : H.PosDef) {s : ActiveState r} (hs : Valid H b s)
    (ht : terminal H b s) {v : Fin r → ℝ} (hv : v ∈ feasible r) (hne : v ≠ s.weights) :
    quadratic H b s.weights < quadratic H b v := by
  let d := v - s.weights
  have hdot : d ⬝ᵥ (b - H *ᵥ s.weights) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j ∈ s.active
    · simp [(hs.outer ht.1).1, Pi.sub_apply, restricted_on hH hj]
    · apply mul_nonpos_of_nonneg_of_nonpos _ (ht.2 j hj)
      simpa [d, hs.off j hj] using hv j
  have hc := curvature hH (show d ≠ 0 from sub_ne_zero.mpr hne)
  have he := quadratic_add (b := b) (w := s.weights) hH d
  rw [show s.weights + d = v by simp [d]] at he
  linarith

private lemma terminal_min (hH : H.PosDef) {s : ActiveState r} (hs : Valid H b s)
    (ht : terminal H b s) : IsMinOn (quadratic H b) (feasible r) s.weights := by
  apply isMinOn_iff.mpr
  intro v hv
  rcases eq_or_ne v s.weights with rfl | hne
  · exact le_rfl
  · exact (terminal_strict hH hs ht hv hne).le

private lemma unique_min (hH : H.PosDef) (hrun : lawsonHansonRun H b run) :
    ∃! w, w ∈ feasible r ∧ IsMinOn (quadratic H b) (feasible r) w := by
  obtain ⟨T, ht, _⟩ := reaches_terminal hH hrun
  have hs := valid_run hH hrun T
  refine ⟨_, ⟨hs.nonneg, terminal_min hH hs ht⟩, fun v hv ↦ ?_⟩
  by_contra hne
  exact (terminal_strict hH hs ht hv.1 hne).not_ge (isMinOn_iff.mp hv.2 _ hs.nonneg)

-- The two moment identities commute with any projection, including a restriction to zero columns.
private lemma project_moments {m n : ℕ} {ι : Type*}
    {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    {β : Fin m → ℝ} (P : Matrix (Fin m) ι ℝ) (hg : Xᵀ * X = (n : ℝ) • D)
    (hb : Xᵀ *ᵥ y = (n : ℝ) • β) :
    (X * P)ᵀ * (X * P) = (n : ℝ) • (Pᵀ * D * P) ∧
      (X * P)ᵀ *ᵥ y = (n : ℝ) • (Pᵀ *ᵥ β) := by
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hg, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  · rw [transpose_mul, ← mulVec_mulVec, hb, mulVec_smul]

private lemma restricted_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (c : ι → ℝ) (hG : G.PosDef) {p : ℝ} (hp : p ≠ 0) :
    (p • G)⁻¹ *ᵥ (p • c) = G⁻¹ *ᵥ c := by
  let := invertibleOfNonzero hp
  rw [G.inv_smul p ((isUnit_iff_isUnit_det G).mp hG.isUnit), smul_mulVec, mulVec_smul, smul_smul]
  simp

private lemma loss_eq {m n : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (hg : (X * P)ᵀ * (X * P) = (n : ℝ) • H)
    (hb : (X * P)ᵀ *ᵥ y = (n : ℝ) • b) (v : Fin r → ℝ) :
    tuningLoss X y P v = y ⬝ᵥ y + (n : ℝ) * quadratic H b v := by
  let M := X * P
  have hlin : y ⬝ᵥ (M *ᵥ v) = (n : ℝ) * (v ⬝ᵥ b) := by
    rw [← dotProduct_transpose_mulVec, hb, dotProduct_smul, smul_eq_mul]
  have hquad : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (n : ℝ) * (v ⬝ᵥ (H *ᵥ v)) := by
    rw [← dotProduct_transpose_mulVec M v (M *ᵥ v), mulVec_mulVec, hg, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  change ∑ i, (y i - (M *ᵥ v) i) ^ 2 = _
  calc
    _ = (y - M *ᵥ v) ⬝ᵥ (y - M *ᵥ v) := by simp [dotProduct, pow_two]
    _ = _ := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (M *ᵥ v) y, hlin, hquad]
      unfold quadratic
      ring

/-- **Summary-statistic NNLS weights for combining polygenic scores.**
For four tuning splits with positive finite sample counts and finitely many component
scores, assume the exact moment identities `X_sᵀ X_s = n_s D` and
`X_sᵀ y_s = n_s β̃_s`, and positive definiteness of `H_s = P_sᵀ D P_s`.
Then residual correlations and every genuinely restricted least-squares solve agree
exactly with their summary-statistic expressions. This is the in-sample specialization
of the reference-LD approximations, not an error bound or an asymptotic assertion.

The exact-arithmetic Lawson–Hanson run starts with zero weights and an empty active
set. In the outer phase it enters an inactive index maximizing a positive residual
correlation (ties may be resolved arbitrarily). In the inner phase it solves the
principal active system, accepts a strictly positive solution, or takes the minimum
ratio step to the nonnegative boundary and releases all zeroed active indices.
Terminal states are repeated. Runs exist, remain feasible, and every run reaches a
terminal state after finitely many transitions and stays there. Its weights are the
unique nonnegative minimizer of the summary quadratic, equivalently of the tuning
residual sum of squares. Inverses act on the active subtype, including the empty set.

The four fitted vectors are averaged with coefficient `1/4`, and the resulting
nonnegative weights are applied to the separate full-data refit matrix `Pfull`, indexed
by the full, unpruned SNP set `Fin mfull`. The tuning matrices and marginal statistics
use the LD-pruned SNP set `Fin m`; no equality or correspondence between these SNP
index sets is assumed.
The Gaussian data-fission prerequisite supplies the pseudo-GWAS split context;
no Gaussian law or unproved prerequisite is assumed here.

Source: L. Xu, Y. Dong, X. Zeng, Z. Bian, G. Zhou, L. Guan and H. Zhao,
"MIXPRS enables multi-population and multi-method polygenic risk scores using summary
statistics", Nature Genetics (2026), Methods, Steps 2–3 and Algorithm 1,
https://doi.org/10.1038/s41588-026-02637-4.

Source: C. L. Lawson and R. J. Hanson, Solving Least Squares Problems, SIAM (1995). -/
public theorem summaryStatisticNNLS
    (m mfull r : ℕ) (hr : 0 < r) (n : Fin 4 → ℕ) (hn : ∀ s, 0 < n s)
    (X : (s : Fin 4) → Matrix (Fin (n s)) (Fin m) ℝ)
    (y : (s : Fin 4) → Fin (n s) → ℝ)
    (P : Fin 4 → Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (β : Fin 4 → Fin m → ℝ)
    (Pfull : Matrix (Fin mfull) (Fin r) ℝ)
    (hGram : ∀ s, (X s)ᵀ * X s = (n s : ℝ) • D)
    (hMarginal : ∀ s, (X s)ᵀ *ᵥ y s = (n s : ℝ) • β s)
    (hPD : ∀ s, ((P s)ᵀ * D * P s).PosDef) :
    let H := fun s => (P s)ᵀ * D * P s
    let b := fun s => (P s)ᵀ *ᵥ β s
    (∀ s,
      (∀ w : Fin r → ℝ,
        (X s * P s)ᵀ *ᵥ (y s - (X s * P s) *ᵥ w) =
          (n s : ℝ) • (b s - H s *ᵥ w)) ∧
      (∀ A : Finset (Fin r),
        let PA := (P s).submatrix id (fun j : A => j.val)
        (((X s * PA)ᵀ * (X s * PA))⁻¹ *ᵥ ((X s * PA)ᵀ *ᵥ y s)) =
          ((PAᵀ * D * PA)⁻¹ *ᵥ (PAᵀ *ᵥ β s))) ∧
      (∃ run, lawsonHansonRun (H s) (b s) run) ∧
      (∃! w, w ∈ feasible r ∧ IsMinOn (quadratic (H s) (b s)) (feasible r) w) ∧
      (∀ w, w ∈ feasible r →
        (IsMinOn (quadratic (H s) (b s)) (feasible r) w ↔
          IsMinOn (tuningLoss (X s) (y s) (P s)) (feasible r) w)) ∧
      (∀ run, lawsonHansonRun (H s) (b s) run →
        (∀ t, (run t).weights ∈ feasible r) ∧
        ∃ T, terminal (H s) (b s) (run T) ∧
          (∀ t, T ≤ t → run t = run T) ∧
          IsMinOn (quadratic (H s) (b s)) (feasible r) (run T).weights)) ∧
    (∀ w : Fin 4 → Fin r → ℝ,
      (∀ s, w s ∈ feasible r ∧
        IsMinOn (quadratic (H s) (b s)) (feasible r) (w s)) →
      averageWeights w ∈ feasible r ∧
      averageWeights w = (1 / 4 : ℝ) • ∑ s, w s ∧
      ensembleCoefficients Pfull w = Pfull *ᵥ averageWeights w) := by
  classical
  dsimp only
  constructor
  · intro s
    obtain ⟨hg, hb⟩ := project_moments (P s) (hGram s) (hMarginal s)
    have hn' : 0 < (n s : ℝ) := by exact_mod_cast hn s
    obtain ⟨run₀, hrun₀⟩ := exists_run hr ((P s)ᵀ * D * P s) ((P s)ᵀ *ᵥ β s)
    refine ⟨?_, ?_, ⟨run₀, hrun₀⟩, unique_min (hPD s) hrun₀, ?_, ?_⟩
    · intro w
      rw [mulVec_sub, mulVec_mulVec, hg, smul_mulVec, hb, smul_sub]
    · intro A
      let PA := (P s).submatrix id (fun j : A ↦ j.val)
      obtain ⟨hGA, hBA⟩ := project_moments PA (hGram s) (hMarginal s)
      rw [hGA, hBA]
      exact restricted_solve _ _ ((hPD s).submatrix (e := fun j : A ↦ j.val) Subtype.val_injective)
        hn'.ne'
    · intro w _
      simp only [isMinOn_iff, loss_eq (X s) (y s) (P s) hg hb, add_le_add_iff_left,
        mul_le_mul_iff_right₀ hn']
    · intro run hrun
      obtain ⟨T, ht, htail⟩ := reaches_terminal (hPD s) hrun
      exact ⟨fun t ↦ (valid_run (hPD s) hrun t).nonneg, T, ht, htail,
        terminal_min (hPD s) (valid_run (hPD s) hrun T) ht⟩
  · intro w hw
    refine ⟨fun j ↦ ?_, rfl, rfl⟩
    simp only [averageWeights, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ ↦ (hw s).1 j)

end WantedExt.Biology.SummaryStatisticNNLSWanted
