/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteTransport
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Find
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Finite-grid categorical choice for the SSA direct method

Exact sums and comparisons for categorical sampling on a finite grid.
The selector uses the upper-inclusive least-index rule on the
positive-endpoint grid `{(i+1)/2^b}`: the least index whose cumulative
mass reaches the threshold. Rounded cumulative arithmetic is not covered.
-/

open scoped ENNReal

@[expose] public section

namespace Cslib.Bioinformatics.CRNGridChoice

/-- Prefix sums of a propensity vector: entries with index below `k`. -/
noncomputable def «prefix» {R : ℕ} (a : Fin R → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => r.val < k), a r

/-- The `i`-th point of the `b`-bit positive-endpoint grid, `(i+1)/2^b`. -/
noncomputable def gridPoint (b : ℕ) (i : Fin (2 ^ b)) : ℝ :=
  (i.val + 1 : ℝ) / (2 ^ b : ℝ)

/-- The empty prefix sum is zero. -/
theorem prefix_zero {R : ℕ} (a : Fin R → ℝ) : «prefix» a 0 = 0 := by
  unfold «prefix»
  rw [Finset.filter_false_of_mem (fun r _ => Nat.not_lt_zero r.val)]
  simp

/-- The full prefix sum is the total mass. -/
theorem prefix_total {R : ℕ} (a : Fin R → ℝ) : «prefix» a R = ∑ r, a r := by
  unfold «prefix»
  rw [Finset.filter_true_of_mem (fun r _ => r.isLt)]

/-- Extending a prefix by one entry adds that entry. -/
theorem prefix_succ {R : ℕ} (a : Fin R → ℝ) {k : ℕ} (hk : k < R) :
    «prefix» a (k + 1) = «prefix» a k + a ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun r : Fin R => r.val < k + 1)
      = insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin R => r.val < k)) := by
    ext r
    simp [le_iff_eq_or_lt, Fin.ext_iff]
  unfold «prefix»
  rw [hset, Finset.sum_insert (by simp)]
  exact add_comm _ _

/-- Prefix sums of a nonnegative vector are monotone. -/
theorem prefix_mono {R : ℕ} (a : Fin R → ℝ) (ha : ∀ r, 0 ≤ a r) :
    Monotone («prefix» a) := by
  intro k l hkl
  unfold «prefix»
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact lt_of_lt_of_le hr hkl
  · intro r _ _
    exact ha r

/-- Grid points are positive. -/
theorem gridPoint_pos {b : ℕ} {i : Fin (2 ^ b)} : 0 < gridPoint b i := by
  unfold gridPoint
  apply div_pos <;> positivity

/-- Grid points are at most one. -/
theorem gridPoint_le_one {b : ℕ} {i : Fin (2 ^ b)} : gridPoint b i ≤ 1 := by
  unfold gridPoint
  refine (div_le_one (by positivity)).mpr ?_
  have his := i.isLt
  have hi : i.val + 1 ≤ 2 ^ b := by omega
  exact_mod_cast hi

/-- For a nonempty vector of nonnegative weights (no positivity of the
total needed), some index's cumulative mass reaches the threshold. -/
theorem exists_select {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) :
    ∃ k, k < R ∧ gridPoint b i * (∑ r, a r) ≤ «prefix» a (k + 1) := by
  have hR : 0 < R := NeZero.pos R
  refine ⟨R - 1, by omega, ?_⟩
  have hsub : R - 1 + 1 = R := by omega
  rw [hsub, prefix_total]
  have htot : 0 ≤ ∑ r, a r := Finset.sum_nonneg (fun r _ => ha r)
  calc gridPoint b i * (∑ r, a r) ≤ 1 * (∑ r, a r) :=
        mul_le_mul_of_nonneg_right gridPoint_le_one htot
    _ = ∑ r, a r := one_mul _

open Classical in
/-- Least index whose cumulative mass reaches the grid threshold
(upper-inclusive): ties go to the lower index; a zero-mass entry is never
selected when the total is positive. -/
noncomputable def select {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) : Fin R :=
  ⟨Nat.find (exists_select a ha i), (Nat.find_spec (exists_select a ha i)).1⟩

open Classical in
/-- The selected index reaches the threshold. -/
theorem select_spec {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) :
    gridPoint b i * (∑ r, a r) ≤ «prefix» a ((select a ha i).val + 1) :=
  (Nat.find_spec (exists_select a ha i)).2

/-- No smaller index reaches the threshold. -/
theorem select_minimal {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) :
    ∀ k, k < (select a ha i).val →
      ¬ gridPoint b i * (∑ r, a r) ≤ «prefix» a (k + 1) := by
  classical
  intro k hk hle
  have hk' : k < Nat.find (exists_select a ha i) := hk
  have hfind := Nat.find_spec (exists_select a ha i)
  have hkR : k < R := lt_trans hk' hfind.1
  exact Nat.find_min (exists_select a ha i) hk' ⟨hkR, hle⟩

/-- For nonnegative weights with positive total mass, `j` is selected
iff the scaled draw `gridPoint b i * (∑ r, a r)` lies in the interval
`(«prefix» a j.val, «prefix» a (j.val + 1)]`. -/
theorem select_eq_iff {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) (j : Fin R)
    (htot : 0 < ∑ r, a r) :
    select a ha i = j ↔
      «prefix» a j.val < gridPoint b i * (∑ r, a r) ∧
      gridPoint b i * (∑ r, a r) ≤ «prefix» a (j.val + 1) := by
  have hpos : 0 < gridPoint b i * (∑ r, a r) := mul_pos gridPoint_pos htot
  constructor
  · intro h
    subst h
    refine ⟨?_, select_spec a ha i⟩
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos (select a ha i).val with h0 | hpos'
    · rw [h0, prefix_zero] at hcon
      exact absurd hcon (not_le_of_gt hpos)
    · have hk : (select a ha i).val - 1 < (select a ha i).val := by omega
      have hcon2 := select_minimal a ha i _ hk
      have hsub : (select a ha i).val - 1 + 1 = (select a ha i).val := by omega
      rw [hsub] at hcon2
      exact hcon2 hcon
  · intro h
    apply Fin.ext
    apply le_antisymm
    · by_contra hcon
      push Not at hcon
      exact (select_minimal a ha i _ hcon) h.2
    · by_contra hcon
      push Not at hcon
      have hle : «prefix» a ((select a ha i).val + 1) ≤ «prefix» a j.val :=
        prefix_mono a ha (show (select a ha i).val + 1 ≤ j.val by omega)
      have hspec := select_spec a ha i
      have hlt : gridPoint b i * (∑ r, a r) < gridPoint b i * (∑ r, a r) :=
        lt_of_le_of_lt (le_trans hspec hle) h.1
      exact lt_irrefl _ hlt

/-- Law of the selected index under a uniform grid draw, as real point masses. -/
noncomputable def gridLaw {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) : Fin R → ℝ :=
  fun j => ((PMF.uniformFintype (Fin (2 ^ b))).map (select a ha) j).toReal

/-- Grid-law masses are grid-hit counts over `2^b`. -/
theorem gridLaw_eq_card_div {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (j : Fin R) :
    gridLaw (b := b) a ha j =
      ((Finset.univ.filter (fun i : Fin (2 ^ b) => select a ha i = j)).card : ℝ) /
        (2 ^ b : ℝ) := by
  have key : ((PMF.uniformFintype (Fin (2 ^ b))).map (select a ha) j) =
      ((Finset.univ.filter
        (fun i : Fin (2 ^ b) => select a ha i = j)).card : ℝ≥0∞) *
        ((Fintype.card (Fin (2 ^ b)) : ℝ≥0∞))⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply, eq_comm (a := j)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [gridLaw, key, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, Fintype.card_fin, div_eq_mul_inv]
  congr 1
  norm_cast

/-- For nonnegative weights with positive total mass, grid-hit counts
are differences of floors of scaled prefix ratios. -/
theorem card_select_eq_floor_sub {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (j : Fin R) (htot : 0 < ∑ r, a r) :
    (Finset.univ.filter (fun i : Fin (2 ^ b) => select a ha i = j)).card =
      (⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋ -
        ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋).toNat := by
  let x (k : ℕ) := (2 ^ b : ℝ) * («prefix» a k / ∑ r, a r)
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hchar (i : Fin (2 ^ b)) : select a ha i = j ↔
      ⌊x j.val⌋ < (i.val : ℤ) + 1 ∧ (i.val : ℤ) + 1 ≤ ⌊x (j.val + 1)⌋ := by
    dsimp only [x]
    rw [select_eq_iff a ha i j htot, gridPoint, div_mul_eq_mul_div, Int.floor_lt,
      Int.le_floor, Int.cast_add, Int.cast_natCast, Int.cast_one]
    apply and_congr
    · rw [lt_div_iff₀' hM, ← mul_div_assoc, div_lt_iff₀ htot]
    · rw [div_le_iff₀' hM, ← mul_div_assoc, le_div_iff₀ htot]
  change _ = (⌊x (j.val + 1)⌋ - ⌊x j.val⌋).toNat
  rw [← Int.card_Ioc]
  refine Finset.card_bij (fun i _ => (i.val : ℤ) + 1) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Ioc.mpr ((hchar i).mp (Finset.mem_filter.mp hi).2)
  · intro i _ k _ h
    exact Fin.ext (by omega)
  · intro n hn
    -- The interval lies in (0, 2^b], so n - 1 is a valid index.
    have hlo : 0 ≤ ⌊x j.val⌋ := Int.floor_nonneg.mpr
      (mul_nonneg hM.le (div_nonneg (Finset.sum_nonneg fun r _ => ha r) htot.le))
    have hhi : ⌊x (j.val + 1)⌋ ≤ ((2 ^ b : ℕ) : ℤ) := by
      have hpre := prefix_mono a ha (show j.val + 1 ≤ R from j.isLt)
      rw [prefix_total] at hpre
      rw [← Int.cast_le (R := ℝ), Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact (Int.floor_le _).trans (mul_le_of_le_one_right hM.le ((div_le_one htot).mpr hpre))
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
    let i : Fin (2 ^ b) := ⟨(n - 1).toNat, by omega⟩
    have hi : (i.val : ℤ) + 1 = n := by dsimp [i]; omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar i).mpr ?_⟩, hi⟩
    rw [hi]
    exact ⟨hl, hu⟩

/-- For nonnegative weights with positive total mass, each grid-law
mass differs from the normalized mass by strictly less than `1 / 2^b`. -/
theorem abs_gridLaw_sub_lt {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (htot : 0 < ∑ r, a r) (j : Fin R) :
    |gridLaw (b := b) a ha j - a j / (∑ r, a r)| < 1 / (2 ^ b : ℝ) := by
  let x (k : ℕ) := (2 ^ b : ℝ) * («prefix» a k / ∑ r, a r)
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hdiff : x (j.val + 1) - x j.val = (2 ^ b : ℝ) * (a j / ∑ r, a r) := by
    dsimp only [x]
    rw [← mul_sub, ← sub_div, prefix_succ a j.isLt, add_sub_cancel_left]
  have hle : x j.val ≤ x (j.val + 1) := by
    rw [← sub_nonneg, hdiff]
    exact mul_nonneg hM.le (div_nonneg (ha j) htot.le)
  have hmass : a j / (∑ r, a r) = (x (j.val + 1) - x j.val) / (2 ^ b : ℝ) := by
    rw [hdiff, mul_div_cancel_left₀ _ hM.ne']
  rw [gridLaw_eq_card_div, card_select_eq_floor_sub a ha j htot,
    ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hle)),
    Int.cast_sub, hmass, ← sub_div, abs_div, abs_of_pos hM, div_lt_div_iff_of_pos_right hM]
  -- The remaining error is the difference of two fractional parts.
  rw [abs_sub_comm, sub_sub_sub_comm, Int.self_sub_floor, Int.self_sub_floor]
  exact Int.abs_sub_lt_one_of_floor_eq_floor (by rw [Int.floor_fract, Int.floor_fract])

/-- For nonnegative weights with positive total mass, total variation
between the grid law and its normalized vector is at most `R / 2^b`. -/
theorem tvDist_gridLaw_le {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (htot : 0 < ∑ r, a r) :
    MathlibExt.Probability.MarkovMixing.tvDist (gridLaw (b := b) a ha)
      (fun j => a j / (∑ r, a r)) ≤ (R : ℝ) / (2 ^ b : ℝ) := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  refine (div_le_self (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_le_two).trans ?_
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] using
    Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ =>
      (abs_gridLaw_sub_lt (b := b) a ha htot j).le

/-- If the approximate weights are componentwise nonnegative, both
totals are positive, and `|a' r - a r| ≤ η * a r` for every `r` (no
`η < 1` needed), the two separately normalized vectors are within `η`
in total variation. -/
theorem tvDist_normalized_le {R : ℕ} (a a' : Fin R → ℝ)
    (η : ℝ) (ha' : ∀ r, 0 ≤ a' r)
    (ha0 : 0 < ∑ r, a r) (ha'0 : 0 < ∑ r, a' r)
    (hrel : ∀ r, |a' r - a r| ≤ η * a r) :
    MathlibExt.Probability.MarkovMixing.tvDist (fun j => a' j / (∑ r, a' r))
      (fun j => a j / (∑ r, a r)) ≤ η := by
  have hsum : (∑ r, |a' r - a r|) ≤ η * (∑ r, a r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => hrel r
  have htotal : |(∑ r, a' r) - (∑ r, a r)| ≤ η * (∑ r, a r) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hsum
  -- Change the denominator first, then the weights. Each step costs at most η / 2.
  refine (MathlibExt.Probability.FiniteTransport.tvDist_triangle _
    (fun j => a' j / (∑ r, a r)) _).trans ?_
  simp only [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  rw [← add_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  apply add_le_add
  · have hmass : (∑ r, |a' r|) = |∑ r, a' r| := by
      simp only [fun r => abs_of_nonneg (ha' r), abs_of_pos ha'0]
    simp only [div_eq_mul_inv, ← mul_sub, abs_mul]
    rw [← Finset.sum_mul, hmass, ← abs_mul, mul_sub, mul_inv_cancel₀ ha'0.ne',
      ← div_eq_mul_inv, one_sub_div ha0.ne', abs_div, abs_of_pos ha0, abs_sub_comm]
    exact (div_le_iff₀ ha0).mpr htotal
  · simp only [div_sub_div_same, abs_div, abs_of_pos ha0]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ ha0).mpr hsum

/-- If the exact weights are nonnegative, `η < 1`, and
`|a' r - a r| ≤ η * a r` for every `r`, the approximate weights are
nonnegative. -/
theorem nonneg_of_rel_le {R : ℕ} (a a' : Fin R → ℝ) (η : ℝ)
    (ha : ∀ r, 0 ≤ a r) (hη1 : η < 1)
    (hrel : ∀ r, |a' r - a r| ≤ η * a r) (r : Fin R) : 0 ≤ a' r := by
  refine (mul_nonneg (sub_nonneg.mpr hη1.le) (ha r)).trans ?_
  rw [sub_mul, one_mul]
  exact sub_le_of_abs_sub_le_left (hrel r)

/-- If the exact total is positive, `η < 1`, and
`|a' r - a r| ≤ η * a r` for every `r`, the approximate total is
positive. -/
theorem sum_pos_of_rel_le {R : ℕ} (a a' : Fin R → ℝ) (η : ℝ)
    (ha0 : 0 < ∑ r, a r) (hη1 : η < 1)
    (hrel : ∀ r, |a' r - a r| ≤ η * a r) : 0 < ∑ r, a' r := by
  refine (mul_pos (sub_pos.mpr hη1) ha0).trans_le ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [sub_mul, one_mul]
  exact sub_le_of_abs_sub_le_left (hrel r)

/-- Finite-grid categorical choice under exact-relative propensity
error: for a nonempty index set, nonnegative exact propensities with
positive total, `|a' r - a r| ≤ η * a r` for every `r`, and `0 ≤ η < 1`
(no separate `0 ≤ η` assumption is needed, since the other hypotheses already imply it),
the grid law of the approximate propensities is
within `R / 2^b + η` in total variation of the exact normalized law.
Sums and comparisons are exact; rounded cumulative arithmetic is not
covered. -/
theorem tvDist_gridLaw_approx_le {R b : ℕ} [NeZero R] (a a' : Fin R → ℝ)
    (η : ℝ) (ha : ∀ r, 0 ≤ a r) (ha0 : 0 < ∑ r, a r)
    (hη1 : η < 1) (hrel : ∀ r, |a' r - a r| ≤ η * a r) :
    MathlibExt.Probability.MarkovMixing.tvDist
      (gridLaw (b := b) a' (nonneg_of_rel_le a a' η ha hη1 hrel))
      (fun j => a j / (∑ r, a r)) ≤ (R : ℝ) / (2 ^ b : ℝ) + η := by
  have ha' : ∀ r, 0 ≤ a' r := nonneg_of_rel_le a a' η ha hη1 hrel
  have ha'0 : 0 < ∑ r, a' r :=
    sum_pos_of_rel_le a a' η ha0 hη1 hrel
  have h1 := tvDist_gridLaw_le (b := b) a' ha' ha'0
  have h2 := tvDist_normalized_le a a' η ha' ha0 ha'0 hrel
  have htri := MathlibExt.Probability.FiniteTransport.tvDist_triangle (gridLaw (b := b) a' ha')
    (fun j => a' j / (∑ r, a' r)) (fun j => a j / (∑ r, a r))
  exact le_trans htri (add_le_add h1 h2)

/-- Grid-law masses sum to one. -/
theorem sum_gridLaw {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) :
    ∑ j, gridLaw (b := b) a ha j = 1 := by
  unfold gridLaw
  rw [← ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ j),
    ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]

/-- Grid-law masses are nonnegative. -/
theorem gridLaw_nonneg {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (j : Fin R) : 0 ≤ gridLaw (b := b) a ha j := by
  simp only [gridLaw]
  exact ENNReal.toReal_nonneg

end Cslib.Bioinformatics.CRNGridChoice

end
