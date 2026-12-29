/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.ContinuedLines
public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Poisson
import Domains.Biology.PopulationGenetics.InteractingTrajectories.Resident
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected kink count for Poissonian interacting trajectories

Charge a kink to the pair consisting of its trajectory and the new resident. No pair is
charged twice: the right slope of the upper envelope increases at every change. The charges
can be detected using only intersections of pairs of lines, which gives measurability.

A sufficiently fast birth between two long gaps separates all earlier trajectories from
all later ones. Starting at the smaller index in each charge, test disjoint pairs of gaps
for such a separation. The chance of reaching a given distance without one decays
geometrically, independently of whether the starting index has arrived by the time horizon.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal

namespace WantedExt.Biology.PoissonianInteractingTrajectoriesWanted

open Domains.Biology.PopulationGenetics.InteractingTrajectories

noncomputable section

variable {n : ℕ} {t a : ℕ → ℝ} {s T : ℝ}

private def crossing (u v : Line) : ℝ := (u.eval 0 - v.eval 0) / (v.b - u.b)

private def witness (n : ℕ) (t a : ℕ → ℝ) (T : ℝ) (i j p : ℕ) (s : ℝ) : Prop :=
  0 < s ∧ s ≤ T ∧ p ∈ tops (line t a) n s ∧ (line t a p).b < envSlope (line t a) n s ∧
    topIndex (line t a) n s = j ∧ 0 < clHeight t a n i s

open scoped Classical in
private def charges (n : ℕ) (t a : ℕ → ℝ) (T : ℝ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter fun ij =>
    ∃ p, witness n t a T ij.1 ij.2 p (crossing (line t a p) (line t a ij.2))

private lemma change_witness (ht : IsOrderedInput n t a) (hs : IsResidentChangeTime n t a s) :
    ∃ p ∈ tops (line t a) n s, (line t a p).b < envSlope (line t a) n s := by
  obtain ⟨p, hp, he⟩ := exists_mem_eq_inf' (tops_nonempty (line t a) n s)
    (fun p => (line t a p).b)
  exact ⟨p, hp, he ▸ (((continuedLines_representation ht).2.1 s).mp hs).2⟩

private lemma index_inj (ht : IsOrderedInput n t a) :
    Set.InjOn (topIndex (line t a) n) {s | IsResidentChangeTime n t a s ∧ s ≤ T} := by
  suffices h : ∀ x y, IsResidentChangeTime n t a y → x < y →
      topIndex (line t a) n x ≠ topIndex (line t a) n y by
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun hxy => h y x hx.1 hxy he.symm)
      (le_of_not_gt fun hxy => h x y hy.1 hxy he)
  intro x y hy hxy he
  obtain ⟨p, hp, hlt⟩ := change_witness ht hy
  obtain ⟨hx, -⟩ := topIndex_mem (line t a) n x
  rw [he] at hx
  obtain ⟨hj, hb⟩ := topIndex_mem (line t a) n y
  have h₁ := eval_le_env (line t a) (mem_tops.mp hp).1 x
  have h₂ := Line.eval_sub_eval (line t a (topIndex (line t a) n y)) (line t a p) x y
  rw [(mem_tops.mp hj).2, (mem_tops.mp hp).2, (mem_tops.mp hx).2, hb] at h₂
  linarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy)]

private lemma mem_charges (ht : IsOrderedInput n t a) (i j : ℕ) :
    (i, j) ∈ charges n t a T ↔ i ≤ n ∧ ∃ s, (IsResidentChangeTime n t a s ∧ s ≤ T) ∧
      0 < height n t a i s ∧ topIndex (line t a) n s = j := by
  simp only [charges, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hi, -⟩, p, h⟩
    obtain ⟨hs, hT, hp, hlt, hj, hh⟩ := h
    refine ⟨hi, _, ⟨((continuedLines_representation ht).2.1 _).mpr
      ⟨hs, (envLeftSlope_le hp).trans_lt hlt⟩, hT⟩, ?_, hj⟩
    rwa [height_eq_clHeight ht hi hs.le]
  · rintro ⟨hi, s, ⟨hs, hT⟩, hh, rfl⟩
    have hs0 := (((continuedLines_representation ht).2.1 s).mp hs).1
    obtain ⟨p, hp, hlt⟩ := change_witness ht hs
    obtain ⟨hj, hb⟩ := topIndex_mem (line t a) n s
    refine ⟨⟨hi, topIndex_le _ _ _⟩, p, ?_⟩
    have hc : crossing (line t a p) (line t a (topIndex (line t a) n s)) = s := by
      unfold crossing
      rw [div_eq_iff (sub_ne_zero.mpr (hlt.trans_eq hb.symm).ne')]
      have h := Line.eval_sub_eval (line t a p) (line t a (topIndex (line t a) n s)) 0 s
      rw [(mem_tops.mp hp).2, (mem_tops.mp hj).2] at h
      linarith
    rw [hc]
    rw [height_eq_clHeight ht hi hs0.le] at hh
    exact ⟨hs0, hT, hp, hlt, rfl, hh⟩

private lemma kinks_eq (ht : IsOrderedInput n t a) (T : ℝ) :
    kinksUpTo n t a T = (charges n t a T).card := by
  let S := {s | IsResidentChangeTime n t a s ∧ s ≤ T}
  have hS : S.Finite := Set.Finite.of_injOn (f := topIndex (line t a) n)
    (t := ↑(range (n + 1))) (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (topIndex_le _ _ _)))
    (index_inj ht) (Finset.finite_toSet _)
  let F (s : ℝ) := (range (n + 1)).filter fun i => 0 < height n t a i s ∧
    leftSlope n t a i s ≠ slope n t a i s
  change ∑ᶠ s ∈ S, (F s).card = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, ← card_sigma]
  refine card_bij (fun x _ => (x.2, topIndex (line t a) n x.1)) ?_ ?_ ?_
  · rintro ⟨s, i⟩ hx
    obtain ⟨hs, hi⟩ := mem_sigma.mp hx
    obtain ⟨hi, hh, -⟩ := mem_filter.mp hi
    exact (mem_charges ht _ _).mpr ⟨Nat.le_of_lt_succ (mem_range.mp hi), s,
      hS.mem_toFinset.mp hs, hh, rfl⟩
  · rintro ⟨s, i⟩ hx ⟨u, j⟩ hy he
    have heq : s = u := index_inj ht (hS.mem_toFinset.mp (mem_sigma.mp hx).1)
      (hS.mem_toFinset.mp (mem_sigma.mp hy).1) (congrArg Prod.snd he)
    have hij : i = j := congrArg Prod.fst he
    subst u j
    rfl
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, s, hs, hh, rfl⟩ := (mem_charges ht i j).mp hij
    exact ⟨⟨s, i⟩, mem_sigma.mpr ⟨hS.mem_toFinset.mpr hs, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hh, leftSlope_ne_slope ht hs.1 hi hh⟩⟩, rfl⟩

/-! ### Detecting charges measurably -/

section Measurability

variable {X : Type*} [MeasurableSpace X] {L : X → ℕ → Line} {u : X → ℝ}

private def MeasLine (l : X → Line) : Prop :=
  Measurable (fun x => (l x).b) ∧ ∀ v : X → ℝ, Measurable v →
    Measurable fun x => (l x).eval (v x)

private lemma meas_env (h : ∀ i ≤ n, MeasLine fun x => L x i) (hu : Measurable u) :
    Measurable fun x => env (L x) n (u x) :=
  Finset.measurable_range_sup'' (f := fun i x => (L x i).eval (u x))
    fun i hi => (h i hi).2 u hu

private lemma meas_tops (h : ∀ i ≤ n, MeasLine fun x => L x i) (hu : Measurable u) :
    Measurable fun x => tops (L x) n (u x) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_tops]
  by_cases hi : i ≤ n
  · simp only [hi, true_and]
    exact measurableSet_setOfPred.mp (measurableSet_eq_fun ((h i hi).2 u hu) (meas_env h hu))
  · simp only [hi, false_and]; exact measurable_const

private lemma meas_slope (h : ∀ i ≤ n, MeasLine fun x => L x i) (hu : Measurable u) :
    Measurable fun x => envSlope (L x) n (u x) := by
  let f (z : X × Finset ℕ) := if hs : z.2.Nonempty then
    z.2.sup' hs (fun i => if i ≤ n then (L z.1 i).b else 0) else (0 : ℝ)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro S
    by_cases hs : S.Nonempty
    · simp only [f, dite_eq_left hs]
      let b (i : ℕ) (x : X) := if i ≤ n then (L x i).b else (0 : ℝ)
      have hb : Measurable (S.sup' hs b) := by
        apply Finset.measurable_sup'
        intro i _
        by_cases hi : i ≤ n
        · simpa only [b, ite_eq_left hi] using (h i hi).1
        · simp only [b, ite_eq_right hi]; exact measurable_const
      simpa only [show S.sup' hs b = fun x => S.sup' hs (fun i => b i x) from
        funext (Finset.sup'_apply hs b), b] using hb
    · simp only [f, dite_eq_right hs]; exact measurable_const
  convert hf.comp (measurable_id.prodMk (meas_tops h hu)) using 1
  ext x
  simp only [Function.comp_apply, id_eq, f, dite_eq_left (tops_nonempty _ _ _), envSlope]
  exact Finset.sup'_congr _ rfl fun i hi => (ite_eq_left (mem_tops.mp hi).1).symm

/-- **Measurability of continued lines.** For coordinatewise measurable birth times and initial
slopes, each continued line has measurable slope and measurable value at any measurable time. -/
public lemma _root_.Domains.Biology.PopulationGenetics.InteractingTrajectories.measurable_line
    {b c : X → ℕ → ℝ} (hb : ∀ i, Measurable fun x => b x i)
    (hc : ∀ i, Measurable fun x => c x i) (i : ℕ) :
    Measurable (fun x => (line (b x) (c x) i).b) ∧ ∀ v : X → ℝ, Measurable v →
      Measurable fun x => (line (b x) (c x) i).eval (v x) := by
  change MeasLine fun x => line (b x) (c x) i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero =>
      simp only [MeasLine, line_zero, Line.eval, zero_mul, add_zero]
      exact ⟨measurable_const, fun _ _ => measurable_const⟩
    | succ k =>
      have h : ∀ j ≤ k, MeasLine fun x => line (b x) (c x) j :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      simp only [MeasLine, line_succ, Line.eval]
      have hd := (meas_slope h (hb (k + 1))).add (hc (k + 1))
      exact ⟨hd, fun v hv => ((meas_env h (hb (k + 1))).sub measurable_const).add
        (hd.mul (hv.sub (hb (k + 1))))⟩

private lemma meas_index (h : ∀ i, MeasLine fun x => L x i) (hu : Measurable u) (k : ℕ) :
    Measurable fun x => topIndex (L x) k (u x) := by
  let F (x : X) := (tops (L x) k (u x)).filter fun j => (L x j).b = envSlope (L x) k (u x)
  have hF : Measurable F := by
    apply measurable_finset_iff.mpr
    intro j
    simp only [F, mem_filter]
    apply measurableSet_setOfPred.mp
    exact (measurableSet_setOfPred.mpr (measurable_finset_iff.mp
      (meas_tops (n := k) (fun i _ => h i) hu) j)).inter
      (measurableSet_eq_fun (h j).1 (meas_slope (fun i _ => h i) hu))
  let pick (S : Finset ℕ) := if hs : S.Nonempty then S.min' hs else 0
  have he : (fun x => topIndex (L x) k (u x)) = pick ∘ F := by
    funext x
    have hn : (F x).Nonempty := ⟨_, mem_filter.mpr (topIndex_mem _ _ _)⟩
    simp only [Function.comp_apply, pick, dite_eq_left hn]
    rfl
  rw [he]
  exact (Measurable.of_discrete (f := pick)).comp hF

private lemma meas_charges {b c : X → ℕ → ℝ} (hb : ∀ i, Measurable fun x => b x i)
    (hc : ∀ i, Measurable fun x => c x i) (k : ℕ) (T : ℝ) :
    Measurable fun x => charges k (b x) (c x) T := by
  classical
  let L x := line (b x) (c x)
  have h : ∀ i, MeasLine fun x => L x i := measurable_line hb hc
  apply measurable_finset_iff.mpr
  rintro ⟨i, j⟩
  simp only [charges, mem_filter]
  apply measurableSet_setOfPred.mp
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_setOfPred.mpr measurable_const) ?_
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro p
  let u (x : X) := crossing (L x p) (L x j)
  have hu : Measurable u := (((h p).2 _ measurable_const).sub
    ((h j).2 _ measurable_const)).div ((h j).1.sub (h p).1)
  have hb' : Measurable fun x => birth (b x) i := by
    by_cases hi : i = 0
    · simp only [birth, ite_eq_left hi]; exact measurable_const
    · simp only [birth, ite_eq_right hi]; exact hb i
  have hh : Measurable fun x => clHeight (b x) (c x) k i (u x) :=
    Measurable.ite (measurableSet_lt hu hb') measurable_const
      (measurable_const.max ((((h i).2 u hu).sub (meas_env (n := k) (fun l _ => h l) hu)).add
        measurable_const))
  have hp := measurableSet_setOfPred.mpr (measurable_finset_iff.mp
    (meas_tops (n := k) (fun l _ => h l) hu) p)
  exact (measurableSet_lt measurable_const hu).inter ((measurableSet_le hu measurable_const).inter
    (hp.inter ((measurableSet_lt (h p).1 (meas_slope (n := k) (fun l _ => h l) hu)).inter
      ((measurableSet_eq_fun (meas_index h hu k) measurable_const).inter
        (measurableSet_lt measurable_const hh)))))

end Measurability

/-! ### A separator between two birth indices -/

private def present (n : ℕ) (t a : ℕ → ℝ) (i : ℕ) (s : ℝ) : Prop :=
  t i ≤ s ∧ 0 < (line t a i).eval s - env (line t a) n s + 1

private lemma charge_present (ht : IsOrderedInput n t a) (hz : t 0 = 0) {i j : ℕ}
    (h : (i, j) ∈ charges n t a T) :
    max i j ≤ n ∧ ∃ s, present n t a (min i j) s ∧ present n t a (max i j) s := by
  obtain ⟨hi, s, ⟨hs, -⟩, hh, rfl⟩ := (mem_charges ht i j).mp h
  have hs0 := (((continuedLines_representation ht).2.1 s).mp hs).1
  have hb (l : ℕ) : birth t l = t l := by
    by_cases h0 : l = 0 <;> simp [birth, h0, hz]
  have h₁ : present n t a i s := by
    rw [height_eq_clHeight ht hi hs0.le, clHeight, hb] at hh
    split_ifs at hh with hlt
    · exact (lt_irrefl _ hh).elim
    · exact ⟨not_lt.mp hlt, (lt_max_iff.mp hh).resolve_left (lt_irrefl _)⟩
  have hj := (topIndex_mem (line t a) n s).1
  have h₂ : present n t a (topIndex (line t a) n s) s := by
    constructor
    · rcases birth_le_of_mem_tops ht hj with hlt | he
      · rw [← hb]; exact hlt.le
      · rw [he, hz]; exact hs0.le
    · rw [(mem_tops.mp hj).2]; simp
  refine ⟨max_le hi (topIndex_le _ _ _), s, ?_⟩
  rcases le_total i (topIndex (line t a) n s) with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨h₁, h₂⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨h₂, h₁⟩

-- Reflect the old line about the middle time: relative to the supporting line there,
-- it was at least -1 and is now at most 0, so after another D it is at most 1.
private lemma separated (ht : IsOrderedInput n t a) (hz : t 0 = 0) {i k : ℕ} (hi : i ≤ k)
    (hk : k + 1 ≤ n) {D : ℝ} (hD : 0 < D) (hprev : t i < t (k + 1) - D)
    (hnext : t (k + 1) + D ≤ s) (hfast : 3 ≤ a (k + 1) * D)
    (h : present n t a i s) : False := by
  let x := t (k + 1)
  have hb : birth t i = t i := by by_cases h0 : i = 0 <;> simp [birth, h0, hz]
  have h0 := quantity_birth_nonneg ht (show i ≤ n by omega)
  rw [hb] at h0
  have h1 := quantity_pos_between i h0 h.2 hprev (by linarith)
  have h2 := quantity_pos_between i h0 h.2 (show t i < x + D by unfold x; linarith) hnext
  obtain ⟨p, hp, he, hb'⟩ := exists_top (line t a) k x
  let l := line t a i
  let m := line t a p
  have hleft : m.eval (x - D) < l.eval (x - D) + 1 := by
    have := eval_le_env (line t a) (show p ≤ n by omega) (x - D)
    change 0 < l.eval (x - D) - env (line t a) n (x - D) + 1 at h1
    change m.eval (x - D) ≤ _ at this
    linarith
  have hmid : l.eval x ≤ m.eval x := (eval_le_env (line t a) hi x).trans_eq he.symm
  have hright : l.eval (x + D) < m.eval (x + D) + 1 := by
    unfold Line.eval at hleft hmid ⊢
    linarith
  have hnew : (line t a (k + 1)).eval (x + D) = m.eval (x + D) - 1 + a (k + 1) * D := by
    rw [line_succ]
    change env (line t a) k x - 1 + (envSlope (line t a) k x + a (k + 1)) * (x + D - x) = _
    rw [← he, ← hb']
    unfold m Line.eval
    ring
  have htop := eval_le_env (line t a) hk (x + D)
  change 0 < l.eval (x + D) - env (line t a) n (x + D) + 1 at h2
  linarith

variable {Ω : Type*} {G A : ℕ → Ω → ℝ} {D c : ℝ}

private def good (G A : ℕ → Ω → ℝ) (D c : ℝ) (k : ℕ) : Set Ω :=
  {ω | D < G k ω ∧ D < G (k + 1) ω ∧ c < A (k + 1) ω}

private def run (G A : ℕ → Ω → ℝ) (T D c : ℝ) (i d : ℕ) : Set Ω :=
  {ω | pitBirth G ω i ≤ T} ∩ ⋂ b ∈ range d, (good G A D c (i + 2 * b))ᶜ

private def code (ij : ℕ × ℕ) : ℕ × ℕ × Fin 4 :=
  let d := max ij.1 ij.2 - min ij.1 ij.2
  (min ij.1 ij.2, d / 2, ⟨if ij.1 ≤ ij.2 then d % 2 else d % 2 + 2, by split <;> omega⟩)

private lemma code_inj : Function.Injective code := by
  rintro ⟨i, j⟩ ⟨k, l⟩ he
  simp only [code, Prod.mk.injEq, Fin.mk.injEq] at he
  split_ifs at he <;> simp only [Prod.mk.injEq] <;> omega

private lemma charge_run {ω : Ω} (hg : ∀ l, 0 < G l ω) (hT : 0 ≤ T)
    (ht : IsOrderedInput (pitCount G T ω) (pitBirth G ω) (fun i => A i ω))
    (hD : 0 < D) (hc : 3 ≤ c * D) {i j : ℕ}
    (h : (i, j) ∈ charges (pitCount G T ω) (pitBirth G ω) (fun i => A i ω) T) :
    ω ∈ run G A T D c (min i j) ((max i j - min i j) / 2) := by
  have hz : pitBirth G ω 0 = 0 := PoissonProcess.arrivalTime_zero _ _
  have hm : StrictMono (pitBirth G ω) := PoissonProcess.arrivalTime_strictMono hg
  obtain ⟨hn, s, hi, hj⟩ := charge_present ht hz h
  constructor
  · change pitBirth G ω (min i j) ≤ T
    cases he : min i j with
    | zero => rwa [hz]
    | succ l =>
      have hl : l < PoissonProcess.count G T.toNNReal ω := by change l < pitCount G T ω; omega
      simpa only [pitBirth, Real.coe_toNNReal T hT] using
        PoissonProcess.arrivalTime_le_of_lt_count (fun l => (hg l).le) hl
  · refine Set.mem_iInter₂.mpr fun b hb hgood => ?_
    let k := min i j + 2 * b
    have hd := mem_range.mp hb
    have hk : k + 2 ≤ max i j := by unfold k; omega
    obtain ⟨hp, hq, ha⟩ := hgood
    have hba (l : ℕ) : pitBirth G ω (l + 1) = pitBirth G ω l + G l ω :=
      PoissonProcess.arrivalTime_succ _ _ _
    apply separated ht hz (show min i j ≤ k by unfold k; omega) (by omega) hD _ _ _ hi
    · rw [hba]; exact (hm.monotone (show min i j ≤ k by unfold k; omega)).trans_lt
        (by change D < G k ω at hp; linarith)
    · apply le_trans _ ((hm.monotone hk).trans hj.1)
      rw [hba (k + 1)]
      exact add_le_add_right hq.le _
    · exact hc.trans (mul_le_mul_of_nonneg_right ha.le hD.le)

/-! ### Independence of the next test from previous tests and the arrival event -/

variable [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ≥0} {γ : Measure ℝ}

private lemma independent_coords (hg : iIndepFun G P) (ha : iIndepFun A P)
    (hga : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    iIndepFun (Sum.elim G A) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  let U (f : ℕ → ℝ) := ∀ i ∈ S.toLeft, f i ∈ B (.inl i)
  let V (f : ℕ → ℝ) := ∀ i ∈ S.toRight, f i ∈ B (.inr i)
  have hu : MeasurableSet {f | U f} := by
    simp only [U, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      (measurable_pi_apply i) (hB _ (mem_toLeft.mp hi))
  have hv : MeasurableSet {f | V f} := by
    simp only [V, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      (measurable_pi_apply i) (hB _ (mem_toRight.mp hi))
  have h₁ : (⋂ i ∈ S, Sum.elim G A i ⁻¹' B i) =
      (⋂ i ∈ S.toLeft, G i ⁻¹' B (.inl i)) ∩ (⋂ i ∈ S.toRight, A i ⁻¹' B (.inr i)) := by
    ext ω
    simp [Sum.forall]
  rw [h₁, prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← hg.measure_inter_preimage_eq_mul S.toLeft (sets := fun i => B (.inl i))
      (fun _ hi => hB _ (mem_toLeft.mp hi)),
    ← ha.measure_inter_preimage_eq_mul S.toRight (sets := fun i => B (.inr i))
      (fun _ hi => hB _ (mem_toRight.mp hi))]
  simpa only [U, V, Set.ofPred_forall, Set.preimage_iInter, Set.preimage_ofPred_eq] using!
    hga.measure_inter_preimage_eq_mul _ _ hu hv

private lemma measurable_good (hg : ∀ i, Measurable (G i)) (ha : ∀ i, Measurable (A i))
    (D c : ℝ) (k : ℕ) : MeasurableSet (good G A D c k) :=
  (measurableSet_lt measurable_const (hg k)).inter
    ((measurableSet_lt measurable_const (hg (k + 1))).inter
      (measurableSet_lt measurable_const (ha (k + 1))))

private lemma measurable_run (hg : ∀ i, Measurable (G i)) (ha : ∀ i, Measurable (A i))
    (T D c : ℝ) (i d : ℕ) : MeasurableSet (run G A T D c i d) := by
  have hb : Measurable fun ω => pitBirth G ω i :=
    Finset.measurable_fun_sum (range i) fun j _ => hg j
  exact (measurableSet_le hb measurable_const).inter (MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => (measurable_good hg ha D c (i + 2 * b)).compl)

private abbrev Coord := ℕ ⊕ ℕ

private def project (S : Finset Coord) (j : Coord) (x : S → ℝ) : ℝ :=
  if hj : j ∈ S then x ⟨j, hj⟩ else 0

private lemma meas_project (S : Finset Coord) (j : Coord) : Measurable (project S j) := by
  unfold project
  by_cases hj : j ∈ S
  · simp only [dite_eq_left hj]; exact measurable_pi_apply _
  · simp only [dite_eq_right hj]; exact measurable_const

private def sample (G A : ℕ → Ω → ℝ) (S : Finset Coord) (ω : Ω) (j : S) : ℝ :=
  Sum.elim G A j.val ω

omit [MeasurableSpace Ω] in
private lemma run_preimage (G A : ℕ → Ω → ℝ) (T D c : ℝ) (i d : ℕ) (S : Finset Coord)
    (hg : ∀ j < i + 2 * d, Sum.inl j ∈ S) (ha : ∀ j < i + 2 * d, Sum.inr j ∈ S) :
    sample G A S ⁻¹' run (fun j => project S (.inl j)) (fun j => project S (.inr j)) T D c i d =
      run G A T D c i d := by
  ext ω
  simp only [Set.mem_preimage, run, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
    Set.mem_compl_iff, pitBirth, PoissonProcess.arrivalTime]
  refine and_congr (iff_of_eq (congrArg (· ≤ T) (sum_congr rfl fun j hj => ?_))) ?_
  · have hj' := mem_range.mp hj
    simp [project, hg j (by omega), sample]
  · refine forall_congr' fun b => forall_congr' fun hb => ?_
    have hb' := mem_range.mp hb
    simp [good, project, hg (i + 2 * b) (by omega), hg (i + 2 * b + 1) (by omega),
      ha (i + 2 * b + 1) (by omega), sample]

private lemma run_succ_measure (hg : ∀ i, AEMeasurable (G i) P)
    (ha : ∀ i, AEMeasurable (A i) P) (h : iIndepFun (Sum.elim G A) P)
    (T D c : ℝ) (i d : ℕ) :
    P (run G A T D c i (d + 1)) = P (run G A T D c i d) * P (good G A D c (i + 2 * d))ᶜ := by
  let k := i + 2 * d
  let S := (range k).disjSum (range k)
  let U : Finset Coord := {.inl k, .inl (k + 1), .inr (k + 1)}
  have hdis : Disjoint S U := by
    simp [U, S, disjoint_insert_right, disjoint_singleton_right]
  have hm : ∀ j, AEMeasurable (Sum.elim G A j) P := by
    rintro (j | j)
    · exact hg j
    · exact ha j
  have hind : IndepFun (sample G A S) (sample G A U) P := h.indepFun_finset₀ S U hdis hm
  have hp := run_preimage G A T D c i d S (fun j hj => by simp [S, k, hj])
    (fun j hj => by simp [S, k, hj])
  have hq : sample G A U ⁻¹' (good (fun j => project U (.inl j))
      (fun j => project U (.inr j)) D c k)ᶜ = (good G A D c k)ᶜ := by
    ext ω
    simp [good, project, sample, U]
  have he : run G A T D c i (d + 1) = run G A T D c i d ∩ (good G A D c k)ᶜ := by
    ext ω
    simp [run, range_add_one, k, and_left_comm, and_comm]
  rw [he, ← hp, ← hq]
  exact hind.measure_inter_preimage_eq_mul _ _
    (measurable_run (fun _ => meas_project _ _) (fun _ => meas_project _ _) _ _ _ _ _)
    (measurable_good (fun _ => meas_project _ _) (fun _ => meas_project _ _) _ _ _).compl

private lemma run_nullMeasurable (hg : ∀ i, AEMeasurable (G i) P)
    (ha : ∀ i, AEMeasurable (A i) P) (T D c : ℝ) (i d : ℕ) :
    NullMeasurableSet (run G A T D c i d) P := by
  let S := (range (i + 2 * d)).disjSum (range (i + 2 * d))
  have hm : AEMeasurable (sample G A S) P := by
    apply AEMeasurable.of_eval
    rintro ⟨j | j, _⟩
    · exact hg j
    · exact ha j
  rw [← run_preimage G A T D c i d S (fun j hj => by simp [S, hj])
    (fun j hj => by simp [S, hj])]
  exact hm.nullMeasurableSet_preimage
    (measurable_run (fun _ => meas_project _ _) (fun _ => meas_project _ _) _ _ _ _ _)

variable [IsProbabilityMeasure P]

private lemma failure_measure (hg : ∀ i, HasLaw (G i) (expMeasure r) P)
    (ha : ∀ i, HasLaw (A i) γ P) (hind : iIndepFun G P)
    (hga : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) (D c : ℝ) (k : ℕ) :
    P (good G A D c k)ᶜ = 1 - expMeasure r (Set.Ioi D) * expMeasure r (Set.Ioi D) *
      γ (Set.Ioi c) := by
  have hnull : NullMeasurableSet (good G A D c k) P :=
    (nullMeasurableSet_lt aemeasurable_const (hg k).aemeasurable).inter
      ((nullMeasurableSet_lt aemeasurable_const (hg (k + 1)).aemeasurable).inter
        (nullMeasurableSet_lt aemeasurable_const (ha (k + 1)).aemeasurable))
  rw [measure_compl₀ hnull (measure_ne_top _ _), measure_univ]
  let U := {f : ℕ → ℝ | D < f k ∧ D < f (k + 1)}
  have hu : MeasurableSet U :=
    (measurableSet_lt measurable_const (measurable_pi_apply k)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply (k + 1)))
  have he : good G A D c k = (fun ω i => G i ω) ⁻¹' U ∩
      (fun ω i => A i ω) ⁻¹' {f | c < f (k + 1)} := by ext; simp [good, U, and_assoc]
  rw [he, hga.measure_inter_preimage_eq_mul _ _ hu
    (measurableSet_lt measurable_const (measurable_pi_apply (k + 1)))]
  change 1 - P (G k ⁻¹' Set.Ioi D ∩ G (k + 1) ⁻¹' Set.Ioi D) *
    P (A (k + 1) ⁻¹' Set.Ioi c) = _
  rw [(hind.indepFun (Nat.ne_of_lt (Nat.lt_succ_self k))).measure_inter_preimage_eq_mul
    _ _ measurableSet_Ioi measurableSet_Ioi]
  congr 1
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) ((hg k).measure_eq (p := fun x => D < x)
    measurableSet_Ioi) ((hg (k + 1)).measure_eq (p := fun x => D < x) measurableSet_Ioi))
    ((ha (k + 1)).measure_eq (p := fun x => c < x) measurableSet_Ioi)

private lemma thresholds [IsProbabilityMeasure γ] (hr : 0 < r) (hγ : γ (Set.Iic 0) = 0) :
    ∃ D c : ℝ, 0 < D ∧ 3 ≤ c * D ∧
      1 - expMeasure r (Set.Ioi D) * expMeasure r (Set.Ioi D) * γ (Set.Ioi c) < 1 := by
  have hex : ∃ c : ℝ, 0 < c ∧ 0 < γ (Set.Ioi c) := by
    by_contra! h
    have hnull : γ (⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1))) = 0 :=
      measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h _ (by positivity))
    have hsub : Set.Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1)) := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_Ioi.mp hx)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have hzero := measure_mono_null hsub hnull
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), hγ,
      measure_univ, tsub_zero] at hzero
    exact one_ne_zero hzero
  obtain ⟨c, hc, hpos⟩ := hex
  let D := 3 / c
  have hD : 0 < D := by unfold D; positivity
  have hr' : 0 < (r : ℝ) := hr
  have := isProbabilityMeasure_expMeasure hr'
  have hg : 0 < expMeasure r (Set.Ioi D) := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
      ← ofReal_cdf, cdf_expMeasure_eq hr', ite_eq_left hD.le]
    exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (sub_lt_self _ (Real.exp_pos _)))
  exact ⟨D, c, hD, by unfold D; rw [mul_div_cancel₀ _ hc.ne'],
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (mul_ne_zero (mul_ne_zero hg.ne' hg.ne') hpos.ne')⟩

private lemma run_measure (hg : ∀ i, HasLaw (G i) (expMeasure r) P)
    (ha : ∀ i, HasLaw (A i) γ P) (hind : iIndepFun G P) (haind : iIndepFun A P)
    (hga : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) (T D c : ℝ) (i d : ℕ) :
    P (run G A T D c i d) = P {ω | pitBirth G ω i ≤ T} *
      (1 - expMeasure r (Set.Ioi D) * expMeasure r (Set.Ioi D) * γ (Set.Ioi c)) ^ d := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [run_succ_measure (fun l => (hg l).aemeasurable) (fun l => (ha l).aemeasurable)
      (independent_coords hind haind hga), ih, failure_measure hg ha hind hga, pow_succ, mul_assoc]

/-! ### Measurability and mean of the stopped count -/

omit [MeasurableSpace Ω] in
/-- **Ordered Poissonian input.** On a path with positive gaps and initial slopes, the first `n`
arrival times and their slopes form an ordered input for every `n`. -/
public lemma _root_.Domains.Biology.PopulationGenetics.InteractingTrajectories.pitBirth_isOrdered
    {ω : Ω} (hg : ∀ i, 0 < G i ω) (ha : ∀ i, 0 < A i ω) (n : ℕ) :
    IsOrderedInput n (pitBirth G ω) (fun i => A i ω) := by
  have hm : StrictMono (pitBirth G ω) := PoissonProcess.arrivalTime_strictMono hg
  have hz : pitBirth G ω 0 = 0 := PoissonProcess.arrivalTime_zero _ _
  exact ⟨fun _ => hz.ge.trans (hm.monotone (Nat.zero_le _)), fun _ _ _ h _ => hm h,
    fun i _ _ => ha i⟩

omit [IsProbabilityMeasure P] in
private lemma measurable_kinks (hr : 0 < r) (hg : ∀ i, HasLaw (G i) (expMeasure r) P)
    (hind : iIndepFun G P) (ha : ∀ i, HasLaw (A i) γ P) (hpos : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω)
    (T : ℝ) : AEMeasurable (fun ω => (pitKinks G A T ω : ℝ≥0∞)) P := by
  let F (z : ((ℕ → ℝ) × (ℕ → ℝ)) × ℕ) := (charges z.2 z.1.1 z.1.2 T).card
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro k
    exact (Measurable.of_discrete (f := Finset.card)).comp
      (meas_charges (b := Prod.fst) (c := Prod.snd) (fun i => (measurable_pi_apply i).comp
        measurable_fst) (fun i => (measurable_pi_apply i).comp measurable_snd) k T)
  have hb : AEMeasurable (pitBirth G) P := .of_eval fun i =>
    Finset.aemeasurable_fun_sum (range i) fun l _ => (hg l).aemeasurable
  have hm : AEMeasurable (fun ω i => A i ω) P := .of_eval fun i => (ha i).aemeasurable
  have hn : AEMeasurable (pitCount G T) P :=
    (PoissonProcess.hasLaw_count hr hg hind T.toNNReal).aemeasurable
  refine ((Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp_aemeasurable
    (hF.comp_aemeasurable ((hb.prodMk hm).prodMk hn))).congr ?_
  filter_upwards [PoissonProcess.ae_interarrival_pos hr hg, hpos] with ω hω haω
  simp only [Function.comp_apply, F, pitKinks, kinks_eq (pitBirth_isOrdered hω haω _)]

omit [IsProbabilityMeasure P] in
private lemma sum_probabilities {ι : Type*} [Countable ι] (E : ι → Set Ω)
    (hm : ∀ i, NullMeasurableSet (E i) P) :
    ∑' i, P (E i) = ∫⁻ ω, ∑' i, (E i).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
  rw [lintegral_tsum (f := fun i => (E i).indicator (1 : Ω → ℝ≥0∞))
    (fun i => aemeasurable_const.indicator₀ (hm i))]
  exact tsum_congr fun i => (lintegral_indicator_one₀ (hm i)).symm

private lemma sum_birth (hr : 0 < r) (hg : ∀ i, HasLaw (G i) (expMeasure r) P)
    (hind : iIndepFun G P) (hT : 0 ≤ T) :
    ∑' i, P {ω | pitBirth G ω i ≤ T} ≤ r * ENNReal.ofReal T + 1 := by
  have hm (i : ℕ) : AEMeasurable (fun ω => pitBirth G ω i) P :=
    Finset.aemeasurable_fun_sum (range i) fun l _ => (hg l).aemeasurable
  rw [sum_probabilities _ (fun i => nullMeasurableSet_le (hm i) aemeasurable_const)]
  have he : ∫⁻ ω, (pitCount G T ω : ℝ≥0∞) ∂P = r * ENNReal.ofReal T := by
    have law := PoissonProcess.hasLaw_count hr hg hind T.toNNReal
    unfold pitCount
    rw [law.lintegral_comp (f := fun n : ℕ => (n : ℝ≥0∞)) Measurable.of_discrete.aemeasurable]
    have h := ofReal_integral_eq_lintegral_ofReal
      (integrable_natCast_poissonMeasure (r * T.toNNReal))
      (Eventually.of_forall fun n => Nat.cast_nonneg n)
    simpa only [integral_natCast_poissonMeasure, ENNReal.ofReal_natCast, NNReal.coe_mul,
      Real.coe_toNNReal T hT, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      using h.symm
  calc
    _ ≤ ∫⁻ ω, (pitCount G T ω : ℝ≥0∞) + 1 ∂P := by
      apply lintegral_mono_ae
      filter_upwards [PoissonProcess.ae_interarrival_pos hr hg,
        PoissonProcess.ae_count_monotone hr hg hind] with ω hω hmono
      rw [tsum_eq_sum (s := range (pitCount G T ω + 1))]
      · exact (sum_le_sum fun i _ => Set.indicator_le_self _ _ _).trans
          (by simp)
      · intro i hi
        apply Set.indicator_of_notMem
        intro h
        have hu : i ≤ pitCount G T ω := (PoissonProcess.isLeast_count_arrivalTime hω i).1.trans
          (hmono (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal T hT]; exact h)))
        exact hi (mem_range.mpr (Nat.lt_succ_of_le hu))
    _ = _ := by rw [lintegral_add_right _ measurable_const, he]; simp

private abbrev Label := ℕ × ℕ × Fin 4

omit [IsProbabilityMeasure P] in
private lemma bound_by_runs (hr : 0 < r) (hg : ∀ i, HasLaw (G i) (expMeasure r) P)
    (ha : ∀ i, HasLaw (A i) γ P) (hpos : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω)
    (hT : 0 ≤ T) (hD : 0 < D) (hc : 3 ≤ c * D) :
    ∫⁻ ω, (pitKinks G A T ω : ℝ≥0∞) ∂P ≤ ∑' z : Label, P (run G A T D c z.1 z.2.1) := by
  let E (z : Label) := run G A T D c z.1 z.2.1
  have hm (z : Label) : NullMeasurableSet (E z) P := run_nullMeasurable
    (fun i => (hg i).aemeasurable) (fun i => (ha i).aemeasurable) _ _ _ _ _
  rw [sum_probabilities E hm]
  apply lintegral_mono_ae
  filter_upwards [PoissonProcess.ae_interarrival_pos hr hg, hpos] with ω hω haω
  let C := charges (pitCount G T ω) (pitBirth G ω) (fun i => A i ω) T
  have ht := pitBirth_isOrdered hω haω (pitCount G T ω)
  rw [pitKinks, kinks_eq ht, ← card_image_of_injective C code_inj]
  apply le_trans _ (sum_le_tsum (C.image code))
  have hx (z : Label) (hz : z ∈ C.image code) : (E z).indicator (1 : Ω → ℝ≥0∞) ω = 1 := by
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hz
    exact Set.indicator_of_mem (charge_run hω hT ht hD hc hij) _
  rw [sum_congr rfl hx]
  simp

private lemma sum_labels (f : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    ∑' z : Label, f z.1 * q ^ z.2.1 = 4 * (1 - q)⁻¹ * ∑' i, f i := by
  rw [tsum_prod']
  simp only [tsum_prod', tsum_fintype, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.tsum_mul_right]
  ring

end

/-- **Expected kinks of Poissonian interacting trajectories grow at most linearly.** Let
$G_0, G_1, \ldots$ be independent exponential random variables of rate $r > 0$, let
$A_0, A_1, \ldots$ be independent random variables with the law $\gamma$, a probability measure on
$\mathbb{R}$ with $\gamma((-\infty, 0]) = 0$, and let $G$ and $A$ be independent. For the system
with the birth times $T_i = G_0 + \cdots + G_{i-1}$ and the initial slopes $A_i$, the number $K_T$
of kinks up to the time $T$ is almost everywhere measurable for every $T$, and there is a constant
$C \ge 0$ such that $\mathbb{E}\, K_T \le C (T + 1)$ for every $T \ge 0$.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Proposition 3.5 and its proof (Section 4.4); numbering of
arXiv:2502.11561v4 (the version read). -/
public theorem pit_lintegral_kinks_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Set.Iic 0) = 0) (G A : ℕ → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (expMeasure r) P)
    (hGind : iIndepFun G P) (hA : ∀ i, HasLaw (A i) γ P) (hAind : iIndepFun A P)
    (hGA : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    (∀ T : ℝ, AEMeasurable (fun ω => (pitKinks G A T ω : ℝ≥0∞)) P) ∧ ∃ C : ℝ≥0, ∀ T : ℝ, 0 ≤ T →
      ∫⁻ ω, (pitKinks G A T ω : ℝ≥0∞) ∂P ≤ C * (ENNReal.ofReal T + 1) := by
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 < A i ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simp only [not_lt]
    exact ((hA i).measure_eq (p := fun x => x ≤ 0) measurableSet_Iic).trans hγ
  refine ⟨measurable_kinks hr hG hGind hA hpos, ?_⟩
  obtain ⟨D, c, hD, hc, hq⟩ := thresholds hr hγ
  let q := 1 - expMeasure r (Set.Ioi D) * expMeasure r (Set.Ioi D) * γ (Set.Ioi c)
  have hfin : 4 * (1 - q)⁻¹ * (r + 1 : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')) (by simp)
  refine ⟨(4 * (1 - q)⁻¹ * (r + 1 : ℝ≥0∞)).toNNReal, fun T hT => ?_⟩
  rw [ENNReal.coe_toNNReal hfin, mul_assoc]
  refine (bound_by_runs hr hG hA hpos hT hD hc).trans ?_
  simp_rw [run_measure hG hA hGind hAind hGA]
  rw [sum_labels (fun i => P {ω | pitBirth G ω i ≤ T}) q]
  refine mul_le_mul_right (sum_birth hr hG hGind hT |>.trans ?_) _
  rw [add_mul, one_mul, mul_add, mul_one]
  exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)

end WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
