/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.PeriodSaving

/-!
# An interval core contains a unit reciprocal sum

The zero frequency contributes all subsets. The small frequencies have nonnegative real
part, and the sum of the absolute losses from the remaining frequencies is at most half
the zero-frequency term. Orthogonality then produces a nonempty integral reciprocal sum.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem frequency_lower {B P : ℕ} [NeZero P] {D : Finset ℕ} (hp : P = D.lcm id)
    (hB : 4 ≤ B) (hD : ∀ n ∈ D, AdmissibleDenominator B n) (hc : IsIntervalCore B D)
    (r : ZMod P) : -(2 ^ D.card / (2 * P) : ℝ) ≤ (exponentialProduct D r.valMinAbs).re := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hh : 6 * r.valMinAbs.natAbs ≤ B ^ 140
  · apply le_trans (neg_nonpos.mpr (by positivity))
    apply re_exponentialProduct_nonneg_small (pow_pos hb 140)
      (fun n hn ↦ by exact_mod_cast (hD n hn).2.1) _ hc.2.1.le
    · simpa using (Nat.cast_le (α := ℝ)).mpr hh
    · simpa only [div_eq_mul_inv] using hc.1
  · have hrs := ZMod.natAbs_valMinAbs_le r
    have hhi : 2 * r.valMinAbs.natAbs ≤ D.lcm id := by omega
    have hnorm := norm_exponentialProduct_le_large hB hD hc (lt_of_not_ge hh) hhi
    rw [← hp] at hnorm
    exact (neg_le_neg hnorm).trans (abs_le.mp (Complex.abs_re_le_norm _)).1

private theorem positive_average {B P : ℕ} [NeZero P] {D : Finset ℕ} (hp : P = D.lcm id)
    (hB : 4 ≤ B) (hD : ∀ n ∈ D, AdmissibleDenominator B n) (hc : IsIntervalCore B D) :
    (P : ℝ) < ∑ r : ZMod P, (exponentialProduct D r.valMinAbs).re := by
  let A : ℝ := 2 ^ D.card
  let C : ℝ := A / (2 * P)
  let f (r : ZMod P) := (exponentialProduct D r.valMinAbs).re
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := div_nonneg hA (by positivity)
  have hz : f 0 = A := by
    simp [f, ZMod.valMinAbs_zero, re_exponentialProduct, A]
  have hcount : ((univ.erase (0 : ZMod P)).card : ℝ) ≤ P := by
    exact_mod_cast (show (univ.erase (0 : ZMod P)).card ≤ P by simp [ZMod.card])
  have hother : (P : ℝ) * (-C) ≤ ∑ r ∈ univ.erase (0 : ZMod P), f r := by
    calc
      _ ≤ ((univ.erase (0 : ZMod P)).card : ℝ) * (-C) :=
        mul_le_mul_of_nonpos_right hcount (neg_nonpos.mpr hC)
      _ = ∑ _r ∈ univ.erase (0 : ZMod P), (-C) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun r _ ↦ frequency_lower hp hB hD hc r
  have hmain := (intervalCore_period_bounds hB hD hc).2.2.2
  rw [← hp] at hmain
  have hmain' : 2 * (P : ℝ) < A := by dsimp only [A]; exact_mod_cast hmain
  have hcancel : (P : ℝ) * (-C) = -(A / 2) := by dsimp [C]; field_simp
  change _ < ∑ r : ZMod P, f r
  rw [← univ.sum_erase_add f (mem_univ (0 : ZMod P)), hz]
  linarith

/-- At `B ≥ 4`, an admissible family with the interval-core property contains a subset whose
reciprocal sum equals one. -/
public theorem exists_unit_subset_of_intervalCore {B : ℕ} {D : Finset ℕ} (hB : 4 ≤ B)
    (hD : ∀ n ∈ D, AdmissibleDenominator B n) (hc : IsIntervalCore B D) :
    ∃ s ⊆ D, (∑ n ∈ s, (n : ℝ)⁻¹) = 1 := by
  have hP : 0 < D.lcm id := (intervalCore_period_bounds hB hD hc).1
  have periodNonzero : NeZero (D.lcm id) := ⟨hP.ne'⟩
  exact exists_unit_subset_of_fourier_sum (P := D.lcm id) (fun _ hn ↦ dvd_lcm (f := id) hn)
    hc.2.1 (positive_average rfl hB hD hc)

end MathlibExt.NumberTheory.CrootUnitFractions
