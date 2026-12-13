/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.Instances.Nat
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Adapted
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time reversal of stationary birth–death processes

We observe the process on a fine time grid and retain bounded nearest-neighbor paths. Their
transition matrices are tridiagonal, and positive perturbations have the finite birth–death
balance weights. Stationarity controls the asymmetry of the full two-time law by the probability
of discarded paths. This avoids any uniform bound on the jump rates over the countable state space.
-/

namespace ProbabilityTheory.BirthDeathReversal

open Set Filter Finset MeasureTheory Matrix
open scoped Topology ENNReal NNReal

noncomputable section

section MatrixApproximation

variable {ι : Type*} [Fintype ι]

private def discrepancy (J G : Matrix ι ι ℝ) : ℝ := ∑ x, ∑ y, |J x y - G x y|

private lemma entry_error (J G : Matrix ι ι ℝ) (i j : ι) : |J i j - G i j| ≤ discrepancy J G :=
  (single_le_sum (f := fun y ↦ |J i y - G i y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (single_le_sum (f := fun x ↦ ∑ y, |J x y - G x y|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

private def cut (a b : Finset ι) (g : Matrix ι ι ℝ) := ∑ x ∈ a, ∑ y ∈ b, g x y

private lemma cut_le_error (a b : Finset ι) (J G : Matrix ι ι ℝ) :
    cut a b J - cut a b G ≤ discrepancy J G := by
  simp only [cut, discrepancy, ← sum_sub_distrib]
  calc ∑ x ∈ a, ∑ y ∈ b, (J x y - G x y) ≤ ∑ x ∈ a, ∑ y, |J x y - G x y| := by
         apply sum_le_sum; intro i _
         exact (sum_le_sum fun _ _ ↦ le_abs_self _).trans
           (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
         sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma error_symm (J G : Matrix ι ι ℝ) : discrepancy G J = discrepancy J G := by
  unfold discrepancy; simp_rw [abs_sub_comm (G _ _) (J _ _)]

variable [DecidableEq ι]

private lemma cut_swap (J : Matrix ι ι ℝ) (h : ∀ i, ∑ j, J i j = ∑ j, J j i) (a : Finset ι) :
    cut a aᶜ J = cut aᶜ a J := by
  have eq := sum_congr (s₁ := a) rfl (fun i _ ↦ h i)
  simp_rw [← sum_add_sum_compl a] at eq
  simp only [sum_add_distrib] at eq
  rw [sum_comm (s := a) (t := a) (f := fun i j ↦ J j i)] at eq
  have e := add_left_cancel eq
  unfold cut; rw [sum_comm (s := aᶜ) (t := a) (f := fun x y ↦ J x y)]; exact e

-- For a symmetrizable approximation, cut at the likelihood ratio of the two weights.
-- Its flux defects all have the same sign across the cut, while the stationary law's sum is zero.
omit [DecidableEq ι] in
private lemma skew_bound (J A : Matrix ι ι ℝ) (stat : ∀ i, ∑ j, J i j = ∑ j, J j i)
    (π w : ι → ℝ) (hw : ∀ i, 0 < w i) (db : IsDetailedBalance w A) (nonneg : ∀ i j, 0 ≤ A i j)
    (i j : ι) : J i j - J j i ≤ 4 * discrepancy J (fun x y ↦ π x * A x y) := by
  classical
  let G : Matrix ι ι ℝ := fun x y ↦ π x * A x y
  let r (x : ι) := π x / w x
  have sign {x y} (h : r y ≤ r x) : G y x ≤ G x y := by
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (hw x).le (nonneg x y))
    have form (u v : ι) : r u * (w u * A u v) = G u v := by dsimp [G, r]; field_simp [(hw u).ne']
    rw [form, db x y, form] at h'; exact h'
  have ei := le_abs_self (J i j - G i j) |>.trans (entry_error J G i j)
  have ej := neg_abs_le (J j i - G j i)
  have ej' := entry_error J G j i
  have pos : 0 ≤ discrepancy J G := (abs_nonneg _).trans (entry_error J G i j)
  change J i j - J j i ≤ 4 * discrepancy J G
  by_cases h : r i ≤ r j
  · linarith [sign h]
  let a := univ.filter fun x ↦ r i ≤ r x
  have hi : i ∈ a := by simp [a]
  have hj : j ∈ aᶜ := by simp [a, lt_of_not_ge h]
  have hxy (x) (hx : x ∈ a) (y) (hy : y ∈ aᶜ) : 0 ≤ G x y - G y x := by
    apply sub_nonneg.mpr; apply sign
    have hx' := (mem_filter.mp hx).2
    have hy' : ¬r i ≤ r y := by simpa [a] using hy
    exact (le_of_not_ge hy').trans hx'
  have single : G i j - G j i ≤ ∑ x ∈ a, ∑ y ∈ aᶜ, (G x y - G y x) :=
    (single_le_sum (hxy i hi) hj).trans
      (single_le_sum (fun x hx ↦ sum_nonneg (hxy x hx)) hi)
  have total : (∑ x ∈ a, ∑ y ∈ aᶜ, (G x y - G y x)) = cut a aᶜ G - cut aᶜ a G := by
    simp only [sum_sub_distrib, cut]; rw [sum_comm (s := aᶜ) (t := a)]
  rw [total] at single
  have first := cut_le_error a aᶜ G J
  rw [error_symm] at first
  linarith only [ei, ej, ej', first, cut_le_error aᶜ a J G, cut_swap J stat a, single]

private lemma balance_pow {w : ι → ℝ} {A : Matrix ι ι ℝ} (h : IsDetailedBalance w A) (n : ℕ) :
    IsDetailedBalance w (A ^ n) := by
  have eq : SemiconjBy (diagonal w) A Aᵀ := by
    ext i j; simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] using h i j
  have ep := eq.pow_right n
  change diagonal w * A ^ n = Aᵀ ^ n * diagonal w at ep
  rw [← Matrix.transpose_pow] at ep
  intro i j
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    mul_comm ((A ^ n) j i)] using congrFun₂ ep i j

private lemma pow_nn {A : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : ι) :
    0 ≤ (A ^ n) i j := by
  induction n generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (h k j)

private def near (i j : ℕ) : Prop := i ≤ j + 1 ∧ j ≤ i + 1
private instance : DecidableRel near :=
  fun i j ↦ inferInstanceAs (Decidable (i ≤ j + 1 ∧ j ≤ i + 1))

-- Add a positive rate to each adjacent off-diagonal and choose a conservative diagonal to
-- obtain the finite birth–death balance weights. The diagonal does not affect detailed balance.
private lemma band_skew {K : ℕ} (A J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (band : ∀ i j : Fin (K + 1), ¬near i j → A i j = 0)
    (stat : ∀ i, ∑ j, J i j = ∑ j, J j i) (π : Fin (K + 1) → ℝ) (n : ℕ) (i j : Fin (K + 1)) :
    J i j - J j i ≤ 4 * discrepancy J (fun x y ↦ π x * (A ^ n) x y) := by
  classical
  let M (u : ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
    fun x y ↦ A x y + if near x y then u else 0
  have Mu (u : ℝ) (hu : 0 < u) : J i j - J j i ≤
      4 * discrepancy J (fun x y ↦ π x * (M u ^ n) x y) := by
    let Q : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ := M u - diagonal (fun x ↦ ∑ y, M u x y)
    have eq {x y : Fin (K + 1)} (h : x ≠ y) : Q x y = M u x y := by simp [Q, diagonal_apply_ne _ h]
    have nn (x y) : 0 ≤ M u x y := by dsimp [M]; split_ifs <;> linarith [ha x y]
    have hQ : IsRateMatrix Q :=
      ⟨fun {i j} h ↦ (eq h).symm ▸ nn _ _, fun x ↦ by simp [Q, sum_sub_distrib, diagonal_apply]⟩
    have adj (k : Fin K) : k.castSucc ≠ k.succ := ne_of_lt k.castSucc_lt_succ
    have qa (k : Fin K) : 0 < Q k.castSucc k.succ ∧ 0 < Q k.succ k.castSucc := by
      rw [eq (adj k), eq (adj k).symm]
      have h1 : near k.castSucc k.succ := by simp [near, Fin.val_succ]; omega
      have h2 : near k.succ k.castSucc := ⟨h1.2, h1.1⟩
      simp only [M, h1, h2, ite_true]
      exact ⟨add_pos_of_nonneg_of_pos (ha _ _) hu, add_pos_of_nonneg_of_pos (ha _ _) hu⟩
    have qband (x y : Fin (K + 1)) (hne : x ≠ y) (h₁ : x.val + 1 ≠ y.val) (h₂ : y.val + 1 ≠ x.val) :
        Q x y = 0 := by
      have : x.val ≠ y.val := fun h ↦ hne (Fin.ext h)
      have no : ¬near x y := by unfold near; omega
      simp [eq hne, M, no, band x y no]
    have db := (finite_birth_death_stationary_law hQ qband (fun k ↦ (qa k).2)).1
    let w := finiteBirthDeathWeight Q
    have wp (x) : 0 < w x := Finset.prod_pos fun k _ ↦ div_pos (qa k).1 (qa k).2
    have hp (x) : 0 < w x / ∑ k, w k := div_pos (wp _) (sum_pos (fun k _ ↦ wp k) univ_nonempty)
    have db' : IsDetailedBalance (fun x ↦ w x / ∑ k, w k) (M u) := by
      intro x y; by_cases he : x = y
      · subst y; rfl
      · rw [← eq he, ← eq (Ne.symm he)]; exact db x y
    exact skew_bound J _ stat π _ hp (balance_pow db' n) (pow_nn nn n) i j
  have cont : Continuous M := continuous_matrix fun x y ↦ by
    by_cases hx : near x y <;> simp only [M, hx, ite_true, ite_false] <;> fun_prop
  have c : Continuous (fun u ↦ 4 * discrepancy J (fun x y ↦ π x * (M u ^ n) x y)) := by
    unfold discrepancy; fun_prop
  have zero : M 0 = A := by ext x y; simp [M]
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
    (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (show ∀ᶠ u in 𝓝[>] (0 : ℝ), _ by
      filter_upwards [self_mem_nhdsWithin] with u hu; exact Mu u hu) |>.trans_eq
  simp [zero]

end MatrixApproximation

-- Right holding and finitely many discontinuities suffice to bound a whole trajectory
-- on a compact time interval. No moment estimate on the number of jumps is needed.
private lemma path_bounded {S : Set ℕ} (f : ℝ → S) (T : ℝ)
    (hold : ∀ t, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ico t (t + ε), f u = f t)
    (finite : {t | t ∈ Icc 0 T ∧ ¬ ContinuousAt f t}.Finite) :
    ∃ K : ℕ, ∀ t ∈ Icc 0 T, (f t).val ≤ K := by
  classical
  let D := insert (0 : ℝ) finite.toFinset
  obtain ⟨K, hK⟩ := (D.finite_toSet.image (fun u ↦ (f u).val)).bddAbove
  refine ⟨K, ?_⟩; intro t ht
  let L := D.filter (· ≤ t)
  have hz : (0 : ℝ) ∈ L := mem_filter.mpr ⟨mem_insert_self .., ht.1⟩
  let a := L.max' ⟨0, hz⟩
  have ha : a ∈ L := max'_mem ..
  have hD := (mem_filter.mp ha).1
  have hat := (mem_filter.mp ha).2
  have bound : (f a).val ≤ K := hK ⟨a, hD, rfl⟩
  by_cases e : a = t
  · simpa only [← e] using bound
  have lt := lt_of_le_of_ne hat e
  have cont : ContinuousOn f (Ioc a t) := by
    intro u hu; apply ContinuousAt.continuousWithinAt; by_contra fail
    have u0 : 0 ≤ a := le_max' L _ hz
    have mem : u ∈ D := mem_insert_of_mem <|
      finite.mem_toFinset.mpr ⟨⟨u0.trans hu.1.le, hu.2.trans ht.2⟩, fail⟩
    exact (not_lt_of_ge (le_max' L u (mem_filter.mpr ⟨mem, hu.2⟩))) hu.1
  obtain ⟨ε, he, hstay⟩ := hold a
  let u := min t (a + ε / 2)
  have au : a < u := lt_min lt (by linarith)
  have same := isPreconnected_Ioc.constant cont
    (show u ∈ Ioc a t from ⟨au, min_le_left ..⟩) (right_mem_Ioc.mpr lt)
  rw [← same, hstay u ⟨au.le, (min_le_right ..).trans_lt (by linarith)⟩]; exact bound

private structure Observations {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) where
  y : ℝ → Ω → ℕ
  past : Filtration ℝ m
  seen : ∀ t, Measurable[past t] (y t)
  same : ∀ t s, IdentDistrib (y t) (y s) μ μ
  p : ℝ → ℕ → ℕ → ℝ
  nonneg : ∀ h i j, 0 ≤ p h i j
  step : ∀ {s t : ℝ}, s ≤ t → ∀ {i j : ℕ} {E : Set Ω}, MeasurableSet[past s] E →
    E ⊆ {ω | y s ω = i} → μ.real (E ∩ {ω | y t ω = j}) = μ.real E * p (t - s) i j
  rare : ∀ i j, ¬near i j → Tendsto (fun h : ℝ ↦ p h i j / h) (𝓝[>] 0) (𝓝 0)
  bounded : ∀ T : ℝ, 0 ≤ T → ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t ∈ Icc 0 T, y t ω ≤ K

section Grid
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private abbrev atom (Y : Observations μ) (t : ℝ) (i : ℕ) := {ω | Y.y t ω = i}
private def law (Y : Observations μ) (i : ℕ) := μ.real (atom Y 0 i)

private lemma obsMeas (Y : Observations μ) (t : ℝ) : Measurable (Y.y t) :=
  (Y.seen t).mono (Y.past.le _) le_rfl
private lemma atomPast (Y : Observations μ) (t : ℝ) (i : ℕ) :
    MeasurableSet[Y.past t] (atom Y t i) :=
  (Y.seen t) (measurableSet_singleton i)
private lemma marginal (Y : Observations μ) (s : ℝ) (i : ℕ) : μ.real (atom Y s i) = law Y i :=
  congrArg ENNReal.toReal ((Y.same s 0).measure_mem_eq (measurableSet_singleton i))
private lemma pair (Y : Observations μ) (s h : ℝ) (hh : 0 ≤ h) (i j : ℕ) :
    μ.real (atom Y s i ∩ atom Y (s + h) j) = law Y i * Y.p h i j := by
  rw [Y.step (le_add_of_nonneg_right hh) (atomPast Y s i) Subset.rfl, marginal, add_sub_cancel_left]

-- A retained skeleton stays below the cutoff and either holds or moves one step.
private def gridGood (Y : Observations μ) (K : ℕ) (h : ℝ) (m : ℕ) :=
  {ω | (∀ k ≤ m, Y.y ((k : ℝ) * h) ω ≤ K) ∧
    ∀ k < m, near (Y.y ((k : ℝ) * h) ω) (Y.y (((k + 1 : ℕ) : ℝ) * h) ω)}

private lemma gridGood_zero (Y : Observations μ) (K : ℕ) (h : ℝ) : gridGood Y K h 0 =
    {ω | Y.y 0 ω ≤ K} := by ext; simp [gridGood]
private lemma gridGood_succ (Y : Observations μ) (K : ℕ) (h : ℝ) (m : ℕ) (ω : Ω) :
    ω ∈ gridGood Y K h (m + 1) ↔ ω ∈ gridGood Y K h m ∧ Y.y (((m + 1 : ℕ) : ℝ) * h) ω ≤ K ∧
      near (Y.y ((m : ℝ) * h) ω) (Y.y (((m + 1 : ℕ) : ℝ) * h) ω) := by
  constructor
  · rintro ⟨all, adj⟩
    exact ⟨⟨fun k h ↦ all k (Nat.le_succ_of_le h), fun k h ↦ adj k (Nat.lt_succ_of_lt h)⟩,
      all _ le_rfl, adj _ (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨all, adj⟩, last, step⟩
    constructor
    · intro k hk; rcases hk.eq_or_lt with rfl | hl
      · exact last
      · exact all _ (Nat.le_of_lt_succ hl)
    · intro k hk; rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hl
      · exact step
      · exact adj k hl

private lemma gridGood_meas (Y : Observations μ) (K : ℕ) (h : ℝ) (hh : 0 ≤ h) (m : ℕ) :
    MeasurableSet[Y.past ((m : ℝ) * h)] (gridGood Y K h m) := by
  induction m with
  | zero =>
    have e : ((0 : ℕ) : ℝ) * h = 0 := by simp
    rw [e, gridGood_zero]; exact (Y.seen 0) (measurableSet_Iic (a := K))
  | succ m ih =>
    let t := ((m + 1 : ℕ) : ℝ) * h
    have le : (m : ℝ) * h ≤ t := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh
    have ys : Measurable[Y.past t] (Y.y (m * h)) := (Y.seen _).mono (Y.past.mono le) le_rfl
    have yt := Y.seen t
    have e : gridGood Y K h (m + 1) = gridGood Y K h m ∩ {ω | Y.y t ω ≤ K} ∩
        {ω | near (Y.y (m * h) ω) (Y.y t ω)} := by
      ext ω
      rw [gridGood_succ]
      simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]; rfl
    rw [e]; refine ((Y.past.mono le _ ih).inter (yt (measurableSet_Iic (a := K)))).inter ?_
    exact (ys.prodMk yt) (Set.to_countable {p : ℕ × ℕ | near p.1 p.2}).measurableSet

private def gridCell (Y : Observations μ) (K : ℕ) (h : ℝ) (m i j : ℕ) :=
  gridGood Y K h m ∩ atom Y 0 i ∩ atom Y ((m : ℝ) * h) j

private lemma cellPast (Y : Observations μ) (K : ℕ) (h : ℝ) (hh : 0 ≤ h) (m i j : ℕ) :
    MeasurableSet[Y.past ((m : ℝ) * h)] (gridCell Y K h m i j) := by
  have start := Y.past.mono (mul_nonneg (Nat.cast_nonneg m) hh) _ (atomPast Y 0 i)
  exact ((gridGood_meas Y K h hh m).inter start).inter (atomPast Y _ j)

private def bandMatrix (Y : Observations μ) (K : ℕ) (h : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun i j ↦ if near i j then Y.p h i j else 0

variable [IsProbabilityMeasure μ]

-- The possibly substochastic matrix represents exactly the retained paths, not paths
-- with a reflecting boundary at the cutoff.
private lemma cell_mass (Y : Observations μ) (K : ℕ) (h : ℝ) (hh : 0 ≤ h) (m : ℕ)
    (i j : Fin (K + 1)) :
    μ.real (gridCell Y K h m i j) = law Y i * (bandMatrix Y K h ^ m) i j := by
  classical
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; by_cases e : i = j
    · subst j
      have eq : gridCell Y K h 0 i i = atom Y 0 i := by
        ext ω
        simp only [gridCell, gridGood_zero, Nat.cast_zero, zero_mul, mem_inter_iff,
          atom, mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ Nat.le_of_lt_succ i.isLt, h⟩, h⟩⟩
      simp [eq, law]
    · have eq : gridCell Y K h 0 i j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr; rintro ω ⟨⟨_, hi⟩, hj⟩
        exact e (Fin.ext (hi.symm.trans (by simpa [atom] using hj)))
      simp [eq, e]
  | succ m ih =>
    let t := ((m + 1 : ℕ) : ℝ) * h
    let E (k : Fin (K + 1)) := if near k j then gridCell Y K h m i k ∩ atom Y t j else ∅
    have union : gridCell Y K h (m + 1) i j = ⋃ k, E k := by
      ext ω; rw [mem_iUnion]; constructor
      · rintro ⟨⟨hg, hi⟩, hj⟩
        obtain ⟨hp, _, step⟩ := (gridGood_succ ..).mp hg
        let k : Fin (K + 1) := ⟨_, Nat.lt_succ_of_le (hp.1 m le_rfl)⟩
        have hj' : Y.y t ω = j := hj
        have hn : near k j := hj' ▸ step
        exact ⟨k, by dsimp only [E]; rw [ite_eq_left hn]; exact ⟨⟨⟨hp, hi⟩, rfl⟩, hj⟩⟩
      · rintro ⟨k, hk⟩; dsimp only [E] at hk; split_ifs at hk with hn
        · obtain ⟨⟨⟨hp, hi⟩, hk⟩, hj⟩ := hk
          refine ⟨⟨(gridGood_succ ..).mpr ⟨hp, ?_, ?_⟩, hi⟩, hj⟩
          · exact (show Y.y t ω = j from hj) ▸ (Nat.le_of_lt_succ j.isLt)
          · change near (Y.y (m * h) ω) (Y.y t ω)
            rwa [show Y.y (m * h) ω = k from hk, show Y.y t ω = j from hj]
        · exact hk.elim
    have dis : Pairwise (Function.onFun Disjoint E) := by
      intro k l hkl; apply Set.disjoint_left.mpr; intro ω hk hl
      dsimp only [E] at hk hl; split_ifs at hk hl <;> try contradiction
      exact hkl (Fin.ext (hk.1.2.symm.trans hl.1.2))
    have em (k) : MeasurableSet (E k) := by
      dsimp only [E]; split_ifs
      · exact ((Y.past.le _ _ (cellPast Y K h hh m i k))).inter (Y.past.le _ _ (atomPast Y t j))
      · exact MeasurableSet.empty
    rw [union, measureReal_iUnion_fintype dis em, pow_succ, Matrix.mul_apply, Finset.mul_sum]
    apply sum_congr rfl; intro k _; by_cases hk : near k j
    · dsimp only [E]
      have le : (m : ℝ) * h ≤ t := by dsimp [t]; push_cast; nlinarith
      rw [ite_eq_left hk, Y.step (i := (k : ℕ)) le
        (cellPast Y K h hh m i k) (fun _ a ↦ a.2), ih]
      have eq : t - m * h = h := by dsimp [t]; push_cast; ring
      simp [bandMatrix, hk, eq, mul_assoc]
    · simp [E, bandMatrix, hk]

end Grid

section ApproximateBalance
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def mesh (T : ℝ) (n : ℕ) := T / ((n : ℝ) + 1)
private lemma mesh_end (T : ℝ) (n : ℕ) : ((n + 1 : ℕ) : ℝ) * mesh T n = T := by
  unfold mesh; push_cast; field_simp

-- Use only the countable set of sampled times in the cutoff event, so it is measurable even
-- though the assumption gives only coordinate measurability, not joint measurability in time.
private def outside (Y : Observations μ) (T : ℝ) (K : ℕ) : Set Ω :=
  ⋃ (n : ℕ) (k : Fin (n + 2)), {ω | K < Y.y ((k.val : ℝ) * mesh T n) ω}

-- One spatial cutoff works for all meshes of the same compact time interval.
private lemma outside_small (Y : Observations μ) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun K ↦ μ.real (outside Y T K)) atTop (𝓝 0) := by
  have hm (K : ℕ) : MeasurableSet (outside Y T K) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
      (obsMeas Y _) (measurableSet_Ioi (a := K))
  have anti : Antitone (outside Y T) := by
    intro k l h ω mem
    obtain ⟨n, j, e⟩ := mem_iUnion₂.mp mem
    exact mem_iUnion₂.mpr ⟨n, j, lt_of_le_of_lt h e⟩
  have zero : μ (⋂ K, outside Y T K) = 0 := by
    suffices hh : ∀ᵐ ω ∂μ, ω ∉ ⋂ K, outside Y T K by
      have eq : {ω | ¬(ω ∉ ⋂ K, outside Y T K)} = ⋂ K, outside Y T K := by ext; simp
      rw [← eq]; exact ae_iff.mp hh
    filter_upwards [Y.bounded T hT] with ω h
    obtain ⟨K, bnd⟩ := h
    intro bad; obtain ⟨n, k, hk⟩ := mem_iUnion₂.mp (mem_iInter.mp bad K)
    have hmesh : 0 ≤ mesh T n := div_nonneg hT (by positivity)
    have end_le : (k.val : ℝ) * mesh T n ≤ T := by
      calc _ ≤ ((n + 1 : ℕ) : ℝ) * mesh T n :=
             mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) hmesh
           _ = T := mesh_end T n
    exact (not_lt_of_ge (bnd _ ⟨mul_nonneg (Nat.cast_nonneg _) hmesh, end_le⟩)) hk
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun k ↦ (hm k).nullMeasurableSet) anti
    ⟨0, measure_ne_top μ _⟩
  rw [zero] at lim
  exact (show Tendsto _ _ (𝓝 ((0 : ℝ≥0∞).toReal)) from (ENNReal.tendsto_toReal (by simp)).comp lim)

private def jumpError (Y : Observations μ) (K : ℕ) (h : ℝ) :=
  ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), if near i j then 0 else law Y i * Y.p h i j

omit [IsProbabilityMeasure μ] in
private lemma jumpError_small (Y : Observations μ) (K : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * jumpError Y K (mesh T n)) atTop (𝓝 0) := by
  have lim : Tendsto (mesh T) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun n ↦ div_pos hT (by positivity)⟩
    change Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have term (i j : Fin (K + 1)) : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      (if near i j then 0 else law Y i * Y.p (mesh T n) i j)) atTop (𝓝 0) := by
    by_cases e : near i j
    · simp [e]
    · simp only [e, ite_false]
      have h := ((Y.rare i j e).comp lim).const_mul (law Y i * T)
      rw [mul_zero] at h
      apply h.congr; intro n
      dsimp [mesh]; field_simp [hT.ne']
  simpa [jumpError, mul_sum] using tendsto_finsetSum univ (fun (i : Fin (K + 1)) _ ↦
    tendsto_finsetSum univ (fun (j : Fin (K + 1)) _ ↦ term i j))

-- A lost path either visits a high state or has a skipped step between two bounded states.
private lemma lost (Y : Observations μ) {T : ℝ} (hT : 0 ≤ T) (K n : ℕ) :
    μ.real (gridGood Y K (mesh T n) (n + 1))ᶜ ≤ μ.real (outside Y T K) +
      ((n : ℝ) + 1) * jumpError Y K (mesh T n) := by
  let h := mesh T n
  have hp : 0 ≤ h := div_nonneg hT (by positivity)
  let B (k : Fin (n + 1)) (i j : Fin (K + 1)) : Set Ω :=
    if near i j then ∅ else atom Y (k * h) i ∩ atom Y (((k.val + 1 : ℕ) : ℝ) * h) j
  have sub : (gridGood Y K h (n + 1))ᶜ ⊆ outside Y T K ∪ ⋃ k, ⋃ i, ⋃ j, B k i j := by
    intro ω bad; by_cases out : ω ∈ outside Y T K
    · exact Or.inl out
    have bnd (k : ℕ) (hk : k ≤ n + 1) : Y.y (k * h) ω ≤ K := by
      by_contra! fail; exact out (mem_iUnion₂.mpr ⟨n, ⟨k, by omega⟩, fail⟩)
    have existsBad : ∃ k < n + 1, ¬near (Y.y (k * h) ω) (Y.y (((k + 1 : ℕ) : ℝ) * h) ω) := by
      by_contra! ok; exact bad ⟨bnd, ok⟩
    obtain ⟨k, hk, skip⟩ := existsBad
    refine Or.inr (mem_iUnion.mpr ⟨⟨k, hk⟩, mem_iUnion₂.mpr ⟨⟨_, Nat.lt_succ_of_le (bnd k hk.le)⟩,
      ⟨_, Nat.lt_succ_of_le (bnd (k + 1) hk)⟩, ?_⟩⟩)
    dsimp only [B]; rw [ite_eq_right skip]; exact ⟨rfl, rfl⟩
  have cell (k : Fin (n + 1)) (i j : Fin (K + 1)) :
      μ.real (B k i j) = if near i.val j.val then 0 else law Y i * Y.p h i j := by
    by_cases e : near i.val j.val
    · simp [B, e]
    · simp only [B, e, ite_false]
      rw [Nat.cast_succ, add_mul, one_mul]
      exact pair Y (k.val * h) h hp i j
  calc
    _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ μ.real (outside Y T K) + ∑ k, ∑ i, ∑ j, μ.real (B k i j) := by
      apply add_le_add le_rfl; apply (measureReal_iUnion_fintype_le _).trans
      apply sum_le_sum; intro k _; apply (measureReal_iUnion_fintype_le _).trans
      apply sum_le_sum; intro i _; exact measureReal_iUnion_fintype_le _
    _ = _ := by simp only [cell, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
                            Nat.cast_one, jumpError, h]

private def clip (K j : ℕ) : Fin (K + 1) := ⟨min j K, Nat.lt_succ_of_le (min_le_right ..)⟩

private lemma sum_fibers {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (z : Ω → β) (mz : Measurable z) {H : Set Ω} (mh : MeasurableSet H) :
    (∑ k, μ.real (H ∩ {ω | z ω = k})) = μ.real H := by
  rw [← measureReal_iUnion_fintype]
  · congr 1; ext ω; simp
  · intro i j hn; apply Set.disjoint_left.mpr; rintro ω ⟨_, hi⟩ ⟨_, hj⟩; exact hn (hi.symm.trans hj)
  · intro i; exact mh.inter (mz (measurableSet_singleton i))

-- Clipping the endpoints gives a finite table with equal marginals. Its entrywise
-- discrepancy from the retained table is exactly the missing probability mass.
private lemma coarse_bound (Y : Observations μ) (K m : ℕ) (h : ℝ) (hh : 0 ≤ h) (i j : Fin (K + 1)) :
    let z := fun t ω ↦ clip K (Y.y t ω)
    let t := (m : ℝ) * h
    let J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
      fun x y ↦ μ.real ({ω | z 0 ω = x} ∩ {ω | z t ω = y})
    J i j - J j i ≤ 4 * μ.real (gridGood Y K h m)ᶜ := by
  classical
  intro z t J
  let H := gridGood Y K h m
  have mh : MeasurableSet H := Y.past.le _ _ (gridGood_meas Y K h hh m)
  have mz (u) : Measurable (z u) := (measurable_of_countable (clip K)).comp (obsMeas Y u)
  let c (u : ℝ) (i : Fin (K + 1)) := {ω | z u ω = i}
  have mc u i : MeasurableSet (c u i) := mz u (measurableSet_singleton i)
  have rows (x) : ∑ j, J x j = ∑ j, J j x := by
    change (∑ j, μ.real (c 0 x ∩ c t j)) = ∑ j, μ.real (c 0 j ∩ c t x)
    simp_rw [inter_comm (c 0 _) (c t x)]
    rw [sum_fibers (z t) (mz t) (mc ..), sum_fibers (z 0) (mz 0) (mc ..)]
    have eq := (Y.same 0 t).comp (measurable_of_countable (clip K))
    exact congrArg ENNReal.toReal (eq.measure_mem_eq (measurableSet_singleton x))
  let A := bandMatrix Y K h
  let G : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ := fun x y ↦ law Y x * (A ^ m) x y
  have mass (x y : Fin (K + 1)) : μ.real (H ∩ c 0 x ∩ c t y) = G x y := by
    dsimp only [G, A]; rw [← cell_mass Y K h hh m x y]; congr 1; ext ω
    have cl (k : ℕ) (hk : k ≤ K) (i : Fin (K + 1)) : clip K k = i ↔ k = i.val := by
      rw [Fin.ext_iff]; simp [clip, min_eq_left hk]
    by_cases hg : ω ∈ H
    · have h0 := hg.1 0 (Nat.zero_le _); simp only [Nat.cast_zero, zero_mul] at h0
      have ht := hg.1 m le_rfl
      simp only [c, z, gridCell, mem_inter_iff, mem_ofPred_eq, atom, t, cl _ h0, cl _ ht]; rfl
    · change ω ∉ gridGood Y K h m at hg
      simp [gridCell, H, hg]
  have bound := band_skew A J (fun x y ↦ by dsimp [A, bandMatrix]; split_ifs <;> simp [Y.nonneg])
    (fun x y hn ↦ by simp [A, bandMatrix, hn]) rows (fun x ↦ law Y x) m i j
  change J i j - J j i ≤ 4 * discrepancy J G at bound
  have sub (x y : Fin (K + 1)) : G x y ≤ J x y := by
    rw [← mass]; exact measureReal_mono (fun ω h ↦ ⟨h.1.2, h.2⟩)
  have totalJ : (∑ x, ∑ y, J x y) = 1 := by
    change (∑ x, ∑ y, μ.real (c 0 x ∩ c t y)) = 1
    have row (x) : (∑ j, μ.real (c 0 x ∩ c t j)) = μ.real (c 0 x) := sum_fibers _ (mz t) (mc 0 x)
    simp_rw [row]
    simpa [c] using sum_fibers (μ := μ) (z 0) (mz 0) MeasurableSet.univ
  have totalG : (∑ x, ∑ y, G x y) = μ.real H := by
    have row (x) : (∑ j, G x j) = μ.real (H ∩ c 0 x) := by
      simp_rw [← mass]; exact sum_fibers _ (mz t) (mh.inter (mc 0 x))
    simp_rw [row]
    exact sum_fibers _ (mz 0) mh
  have diff : discrepancy J G = μ.real Hᶜ := by
    simp only [discrepancy, abs_of_nonneg (sub_nonneg.mpr (sub _ _)), sum_sub_distrib,
      totalJ, totalG, measureReal_compl mh]; simp
  rwa [diff] at bound

end ApproximateBalance

section Reversal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- First choose the spatial cutoff, then refine the time mesh at that fixed cutoff.
private lemma twoTime_le (Y : Observations μ) {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    μ.real (atom Y 0 i ∩ atom Y T j) ≤ μ.real (atom Y 0 j ∩ atom Y T i) := by
  by_contra! strict
  let D := μ.real (atom Y 0 i ∩ atom Y T j) - μ.real (atom Y 0 j ∩ atom Y T i)
  have hp : 0 < D / 16 := div_pos (sub_pos.mpr strict) (by norm_num)
  obtain ⟨K, small, hi, hj⟩ := (((outside_small Y hT.le).eventually_lt_const hp).and
    ((eventually_gt_atTop i).and (eventually_gt_atTop j))).exists
  obtain ⟨n, jump⟩ := ((jumpError_small Y K hT).eventually_lt_const hp).exists
  let m := n + 1
  let h := mesh T n
  have hh : 0 ≤ h := div_nonneg hT.le (by positivity)
  let I : Fin (K + 1) := ⟨i, by omega⟩
  let J : Fin (K + 1) := ⟨j, by omega⟩
  have cp (k l : ℕ) (hl : l < K) : clip K k = (⟨l, by omega⟩ : Fin (K + 1)) ↔ k = l := by
    rw [Fin.ext_iff]; change min k K = l ↔ k = l; omega
  have b := coarse_bound Y K m h hh I J
  dsimp only at b
  change μ.real ({ω | clip K (Y.y 0 ω) = I} ∩ {ω | clip K (Y.y (m * h) ω) = J}) -
    μ.real ({ω | clip K (Y.y 0 ω) = J} ∩ {ω | clip K (Y.y (m * h) ω) = I}) ≤ _ at b
  simp only [m, h, mesh_end, I, J, cp _ _ hi, cp _ _ hj] at b
  change D ≤ 4 * μ.real (gridGood Y K (mesh T n) (n + 1))ᶜ at b
  linarith only [small, jump, b, lost Y hT.le K n, hp]

private lemma balance (Y : Observations μ) (T : ℝ) (hT : 0 ≤ T) (i j : ℕ) :
    law Y i * Y.p T i j = law Y j * Y.p T j i := by
  have eq : μ.real (atom Y 0 i ∩ atom Y T j) = μ.real (atom Y 0 j ∩ atom Y T i) := by
    rcases hT.eq_or_lt with he | h
    · rw [← he, inter_comm]
    · exact le_antisymm (twoTime_le Y h i j) (twoTime_le Y h j i)
  have p := pair Y 0 T hT i j
  have r := pair Y 0 T hT j i
  simp only [zero_add] at p r
  exact p.symm.trans (eq.trans r)

private abbrev Stamp := ℝ × ℕ
private def cylinder (Y : Observations μ) (l : List Stamp) : Set Ω := {ω | ∀ z ∈ l, Y.y z.1 ω = z.2}
omit [IsProbabilityMeasure μ] in
private lemma cyl_cons (Y : Observations μ) (a : Stamp) (l : List Stamp) :
    cylinder Y (a::l) = atom Y a.1 a.2 ∩ cylinder Y l := by ext; simp [cylinder, atom]

private def forward (Y : Observations μ) (a : Stamp) : List Stamp → ℝ
  | [] => 1
  | b::l => Y.p (b.1 - a.1) a.2 b.2 * forward Y b l
private abbrev ordered (l : List Stamp) := l.Pairwise (fun a b ↦ a.1 ≤ b.1)

omit [IsProbabilityMeasure μ] in
private lemma chain (Y : Observations μ) (a : Stamp) (l : List Stamp) (ord : ordered (a::l))
    {E : Set Ω} (past : MeasurableSet[Y.past a.1] E) (inA : E ⊆ atom Y a.1 a.2) :
    μ.real (E ∩ cylinder Y l) = μ.real E * forward Y a l := by
  induction l generalizing a E with
  | nil => simp [cylinder, forward]
  | cons b l ih =>
    have le := (List.pairwise_cons.mp ord).1 b List.mem_cons_self
    have hp := ((Y.past.mono le _ past).inter (atomPast Y b.1 b.2))
    rw [cyl_cons, ← inter_assoc, ih b (List.pairwise_cons.mp ord).2 hp (fun _ hx ↦ hx.2),
      Y.step le past inA]; simp [forward, mul_assoc]

omit [IsProbabilityMeasure μ] in
private lemma chain_law (Y : Observations μ) (a : Stamp) (l : List Stamp) (ord : ordered (a::l)) :
    μ.real (cylinder Y (a::l)) = law Y a.2 * forward Y a l := by
  rw [cyl_cons, chain Y a l ord (atomPast ..) Subset.rfl, marginal]

private def reflect (τ : ℝ) (a : Stamp) : Stamp := (τ - a.1, a.2)

private lemma lastD_cons (a c : Stamp) (l : List Stamp) : (c::l).getLastD a = l.getLastD c := by
  cases l <;> rfl

omit [IsProbabilityMeasure μ] in
private lemma forward_append (Y : Observations μ) (a : Stamp) (l : List Stamp) (b : Stamp) :
    forward Y a (l ++ [b]) = forward Y a l *
      Y.p (b.1 - (l.getLastD a).1) (l.getLastD a).2 b.2 := by
  induction l generalizing a with
  | nil => simp [forward]
  | cons c l ih => simp only [List.cons_append, forward, ih, lastD_cons, mul_assoc]

private lemma reflected_weight (Y : Observations μ) (τ : ℝ) (a : Stamp) (l : List Stamp)
    (ord : ordered (a::l)) :
    law Y a.2 * forward Y a l =
      match ((a::l).map (reflect τ)).reverse with
      | [] => 1
      | b::r => law Y b.2 * forward Y b r := by
  induction l generalizing a with
  | nil => simp [reflect, forward]
  | cons c l ih =>
    have e := ih c (List.pairwise_cons.mp ord).2
    have le := (List.pairwise_cons.mp ord).1 c List.mem_cons_self
    have db := balance Y (c.1 - a.1) (sub_nonneg.mpr le) a.2 c.2
    cases h : ((c::l).map (reflect τ)).reverse with
    | nil => simp at h
    | cons b r =>
      rw [h] at e
      have last : r.getLastD b = reflect τ c := by
        have hh := congrArg (fun xs : List Stamp ↦ xs.getLastD b) h
        change ((List.map (reflect τ) (c::l)).reverse.getLastD b) = (b::r).getLastD b at hh
        rw [lastD_cons] at hh; simpa using hh.symm
      change law Y a.2 * (Y.p (c.1 - a.1) a.2 c.2 * forward Y c l) = _
      rw [List.map_cons, List.reverse_cons, h]; dsimp only [List.cons_append]
      rw [forward_append, last]; dsimp only [reflect]
      rw [show τ - a.1 - (τ - c.1) = c.1 - a.1 by ring]
      calc _ = (law Y a.2 * Y.p (c.1 - a.1) a.2 c.2) * forward Y c l := by ring
           _ = (law Y c.2 * forward Y c l) * Y.p (c.1 - a.1) c.2 a.2 := by rw [db]; ring
           _ = _ := by rw [e]; ring

-- Sorting the observation times only permutes the constraints on a cylinder; repeated
-- times are not discarded. Reversing the sorted list restores chronological order.
private lemma cylinder_reversal (Y : Observations μ) (τ : ℝ) (l : List Stamp) :
    μ.real (cylinder Y l) = μ.real (cylinder Y (l.map (reflect τ))) := by
  classical
  let r (a b : Stamp) := decide (a.1 ≤ b.1)
  let sorted := l.mergeSort r
  have perm : sorted.Perm l := List.mergeSort_perm ..
  have cp {a b : List Stamp} (p : a.Perm b) : cylinder Y a = cylinder Y b := by
    ext; simp only [cylinder, mem_ofPred_eq, p.mem_iff]
  rw [← cp perm, ← cp (perm.map (reflect τ)), ← cp (List.reverse_perm (sorted.map (reflect τ)))]
  have ord : ordered sorted := by
    simpa [sorted, r] using List.pairwise_mergeSort (le := r)
      (by intro a b c; simpa only [r, decide_eq_true_eq] using
            (le_trans (a := a.1) (b := b.1) (c := c.1)))
      (by intro a b; simp [r, le_total]) l
  cases hs : sorted with
  | nil => simp
  | cons a s =>
    rw [hs] at ord
    have revOrd : ordered (((a::s).map (reflect τ)).reverse) := by
      simp only [ordered, List.pairwise_reverse, List.pairwise_map, reflect, sub_le_sub_iff_left]
      exact ord
    rw [chain_law Y a s ord, reflected_weight Y τ a s ord]
    cases e : ((a::s).map (reflect τ)).reverse with
    | nil => simp at e
    | cons b r => rw [e] at revOrd; exact (chain_law Y b r revOrd).symm

end Reversal

section FromConditionalLaws
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {S : Set ℕ} (X : ℝ → Ω → S) (mX : ∀ t, StronglyMeasurable (X t))

private lemma conditional_step (P : ℝ≥0 → Kernel S S)
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 |
        Filtration.natural X mX t] =ᵐ[μ] fun ω => (P h (X t ω) {k}).toReal)
    {s t : ℝ} (st : s ≤ t) (i j : S) {E : Set Ω}
    (past : MeasurableSet[Filtration.natural X mX s] E) (sub : E ⊆ {ω | X s ω = i}) :
    μ.real (E ∩ {ω | X t ω = j}) = μ.real E * (P (t - s).toNNReal i {j}).toReal := by
  classical
  let A := {ω | X t ω = j}
  have mA : MeasurableSet A := (mX t).measurable (measurableSet_singleton _)
  have e := markov s (t - s).toNNReal j
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr st), add_sub_cancel] at e
  let F := Filtration.natural X mX
  have e' : μ[A.indicator (fun _ ↦ (1 : ℝ)) | F s] =ᵐ[μ] fun ω ↦
      (P (t - s).toNNReal (X s ω) {j}).toReal := by
    have ind : A.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ if X t ω = j then 1 else 0 := by
      funext ω; simp [A, Set.indicator_apply]
    rw [ind]; exact e
  calc
    _ = ∫ ω in E, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const 1 mA, measureReal_restrict_apply mA, inter_comm E A,
        smul_eq_mul, mul_one]
    _ = ∫ ω in E, μ[A.indicator (fun _ ↦ (1 : ℝ)) | F s] ω ∂μ :=
      (setIntegral_condExp (F.le s) ((integrable_const _).indicator mA) past).symm
    _ = ∫ _ in E, (P (t - s).toNNReal i {j}).toReal ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae e', ae_restrict_mem (F.le _ _ past)] with ω eq inE
      rw [eq, show X s ω = i from sub inE]
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

-- Extend atomic transition probabilities by zero off the given state space.
private noncomputable def observationsOf (P : ℝ≥0 → Kernel S S)
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 |
        Filtration.natural X mX t] =ᵐ[μ] fun ω => (P h (X t ω) {k}).toReal)
    (hold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ico t (t + ε), X u ω = X t ω)
    (nonexpl : ∀ᵐ ω ∂μ, ∀ a b : ℝ, {t | t ∈ Icc a b ∧ ¬ ContinuousAt (fun u ↦ X u ω) t}.Finite)
    (rare : ∀ (i j : S), ¬near i j → Tendsto (fun h : ℝ ↦ (P h.toNNReal i {j}).toReal / h)
      (𝓝[>] 0) (𝓝 0))
    (same : ∀ s t, IdentDistrib (X s) (X t) μ μ) : Observations μ := by
  classical
  let p (h : ℝ) (i j : ℕ) : ℝ := if hi : i ∈ S then if hj : j ∈ S then
    (P h.toNNReal ⟨i, hi⟩ {⟨j, hj⟩}).toReal else 0 else 0
  refine { y := fun t ω ↦ (X t ω).val, past := Filtration.natural X mX,
           seen := fun t ↦ measurable_subtype_coe.comp
             (Filtration.stronglyAdapted_natural mX t).measurable,
           same := fun s t ↦ (same s t).comp measurable_subtype_coe,
           p := p, nonneg := ?_, step := ?_, rare := ?_, bounded := ?_ }
  · intro h i j; dsimp [p]; split_ifs <;> positivity
  · intro s t st i j E past sub
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have es : {ω | (X t ω).val = j} = {ω | X t ω = (⟨j, hj⟩ : S)} := by
        ext ω; exact ⟨fun e ↦ Subtype.ext e, fun e ↦ congrArg Subtype.val e⟩
      rw [es]
      simpa [p, hi, hj] using conditional_step X mX P markov st (⟨i, hi⟩ : S) (⟨j, hj⟩ : S) past
        (fun ω hω ↦ Subtype.ext (sub hω))
    all_goals first
      | have empty : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun ω hω ↦ hi ((sub hω) ▸ (X s ω).property))
        simp [empty]
      | have empty : {ω | (X t ω).val = j} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun ω eq ↦ hj (eq ▸ (X t ω).property)); simp [p, hj, empty]
  · intro i j neq; dsimp [p]; split_ifs with hi hj
    · exact rare ⟨i, hi⟩ ⟨j, hj⟩ neq
    all_goals simp
  · intro T hT; filter_upwards [hold, nonexpl] with ω h c
    exact path_bounded (fun t ↦ X t ω) T h (c 0 T)

include mX in
private lemma reverse_law (Y : Observations μ) (hy : ∀ t ω, Y.y t ω = (X t ω).val)
    (n : ℕ) (times : Fin n → ℝ) (τ : ℝ) :
    IdentDistrib (fun ω i ↦ X (times i) ω) (fun ω i ↦ X (τ - times i) ω) μ μ := by
  classical
  have m1 : Measurable (fun ω i ↦ X (times i) ω) := Measurable.of_eval fun i ↦ (mX _).measurable
  have m2 : Measurable (fun ω i ↦ X (τ - times i) ω) := Measurable.of_eval fun i ↦ (mX _).measurable
  refine ⟨m1.aemeasurable, m2.aemeasurable, Measure.ext_of_measureReal_singleton fun x ↦ ?_⟩
  simp only [measureReal_def, Measure.map_apply m1 (measurableSet_singleton _),
    Measure.map_apply m2 (measurableSet_singleton _)]
  let l := List.ofFn (fun i : Fin n ↦ (times i, (x i).val))
  have event (t : Fin n → ℝ) : (fun ω i ↦ X (t i) ω) ⁻¹' {x} =
      cylinder Y (List.ofFn (fun i : Fin n ↦ (t i, (x i).val))) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, cylinder, mem_ofPred_eq,
      List.mem_ofFn]
    constructor
    · intro eq z hz
      obtain ⟨i, hi⟩ := hz; subst z; exact (hy _ _).trans (congrArg Subtype.val (eq i))
    · intro h i; exact Subtype.ext ((hy _ _).symm.trans (h _ ⟨i, rfl⟩))
  rw [event, event]
  simpa only [l, List.map_ofFn, Function.comp_def, reflect, measureReal_def] using
    cylinder_reversal Y τ l

end FromConditionalLaws
end
end ProbabilityTheory.BirthDeathReversal

namespace ProbabilityTheory.BirthDeathReversal

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

/-- **Elapsed-time balance and reversal for stationary nearest-neighbor jump processes.**
Consider a time-homogeneous Markov process on a subset of the nonnegative integers, specified
by its transition kernels conditional on the natural past. Assume common one-time marginals,
almost surely constant paths on a positive right interval at every time and only finitely
many discontinuities on each bounded interval. For each pair of distinct nonneighboring states
$i,j$, suppose the transition
probability from $i$ to $j$ in time $h$ is $o(h)$ as $h$ decreases to zero. Then the common
marginal $\pi$ satisfies $\pi(i)P_t(i,j)=\pi(j)P_t(j,i)$ at every elapsed time $t\ge0$.
Every finite observation vector has the same distribution after time reflection. Neither
irreducibility nor a uniform bound on exit rates is assumed.

Source: F. P. Kelly, *Reversibility and Stochastic Networks*,
[Chapter 1](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch1.pdf), §1.2, Theorem 1.3 and
Lemma 1.5, pp. 6–9, and §1.3, pp. 10–11, for the irreducible stationary birth–death process.
The form with only marginal stationarity and vanishing off-neighbor first-order probabilities
is derived here. -/
public theorem balance_and_reflection (S : Set ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → S) (measurable : ∀ t, StronglyMeasurable (X t))
    (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 |
        Filtration.natural X measurable t] =ᵐ[μ]
        fun ω => (P h (X t ω) {k}).toReal)
    (holding : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ico t (t + ε), X u ω = X t ω)
    (nonexplosive : ∀ᵐ ω ∂μ, ∀ a b : ℝ,
      {t : ℝ | t ∈ Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite)
    (remote : ∀ i j : S, i.val + 1 < j.val ∨ j.val + 1 < i.val →
      Tendsto (fun h : ℝ ↦ (P h.toNNReal i {j}).toReal / h) (𝓝[>] 0) (𝓝 0))
    (stationary : ∀ t, IdentDistrib (X 0) (X t) μ μ) :
    (∀ (t : ℝ≥0) (i j : S), μ {ω | X 0 ω = i} * P t i {j} = μ {ω | X 0 ω = j} * P t j {i}) ∧
      ∀ (n : ℕ) (times : Fin n → ℝ) (τ : ℝ),
        IdentDistrib (fun ω i => X (times i) ω) (fun ω i => X (τ - times i) ω) μ μ := by
  classical
  let Y := observationsOf X measurable P markov holding nonexplosive
    (fun i j hn ↦ remote i j (by unfold near at hn; omega))
    (fun s t ↦ (stationary s).symm.trans (stationary t))
  refine ⟨?_,fun n times τ ↦ reverse_law X measurable Y (fun _ _ ↦ rfl) n times τ⟩
  intro t i j
  have val (k : S) : law Y k.val = μ.real {ω | X 0 ω = k} := by
    unfold law; congr 1;ext ω; exact Subtype.ext_iff.symm
  have prob (k l : S) : Y.p (t:ℝ) k.val l.val = (P t k {l}).toReal := by
    simp [Y,observationsOf,k.property,l.property]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simpa only [ENNReal.toReal_mul, ← measureReal_def, ← val, ← prob] using
    balance Y (t : ℝ) t.property i.val j.val

end ProbabilityTheory.BirthDeathReversal

namespace WantedExt.Probability

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- **Reversibility of stationary birth–death processes.** A stationary, time-homogeneous,
irreducible birth–death process on $\{0,\ldots,K\}$ with $K>0$, or on $\mathbb N$, is reversible.
Its coordinates are measurable, and the Markov property conditions on the entire natural past.
Almost surely the path holds on a positive right interval at each time and has finitely many
discontinuities on every bounded interval. The right-hand off-diagonal rate limits vanish
for nonneighbors. For $n\ge1$, any real times $t_1,\ldots,t_n$ and any $\tau$, the observation
vector has the same joint law at the reflected times $\tau-t_1,\ldots,\tau-t_n$. Times may
be unordered or repeated. The supporting result only needs common one-time marginals, not
irreducibility or an interval state space, and it covers the empty observation vector as well.

Source: F. P. Kelly, *Reversibility and Stochastic Networks* (1979),
[Chapter 1](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch1.pdf), §1.2, definition of
reversibility (p. 5), Theorem 1.3 (pp. 6–8) and Lemma 1.5 (p. 9); §1.3, birth–death processes
(pp. 10–11). -/
public theorem stationary_birth_death_reversible
    (S : Set ℕ)
    (state_space : S = Set.univ ∨ ∃ K : ℕ, 0 < K ∧ S = Set.Iic K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → S) (measurable : ∀ t, StronglyMeasurable (X t))
    (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 |
        Filtration.natural X measurable t] =ᵐ[μ]
        fun ω => (P h (X t ω) {k}).toReal)
    (irreducible : ∀ j k : S, ∃ h : ℝ≥0, 0 < h ∧ 0 < P h j {k})
    (holding : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω)
    (nonexplosive : ∀ᵐ ω ∂μ, ∀ a b : ℝ,
      {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite)
    (q : S → S → ℝ)
    (rates : ∀ j k : S, j ≠ k →
      Tendsto (fun h : ℝ => (P h.toNNReal j {k}).toReal / h)
        (𝓝[>] 0) (𝓝 (q j k)))
    (birth_death : ∀ j k : S, j ≠ k →
      (j : ℕ) + 1 ≠ (k : ℕ) → (k : ℕ) + 1 ≠ (j : ℕ) → q j k = 0)
    (stationary : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
      IdentDistrib (fun ω i => X (times i) ω)
        (fun ω i => X (times i + h) ω) μ μ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (times : Fin n → ℝ) (τ : ℝ),
      IdentDistrib (fun ω i => X (times i) ω)
        (fun ω i => X (τ - times i) ω) μ μ := by
  clear state_space irreducible
  have one (s : ℝ) : IdentDistrib (X 0) (X s) μ μ := by
    have e := (stationary 1 (fun _ ↦ 0) s).comp (measurable_pi_apply (0 : Fin 1))
    simpa only [Function.comp_def,zero_add] using e
  have remote (i j : S) (far : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      Tendsto (fun h : ℝ ↦ (P h.toNNReal i {j}).toReal / h) (𝓝[>] 0) (𝓝 0) := by
    have ne : i ≠ j := by rintro rfl; omega
    simpa only [birth_death i j ne (by omega) (by omega)] using rates i j ne
  have rev := (BirthDeathReversal.balance_and_reflection S μ X measurable P markov
    holding nonexplosive remote one).2
  exact fun n _ times τ ↦ rev n times τ

end WantedExt.Probability
