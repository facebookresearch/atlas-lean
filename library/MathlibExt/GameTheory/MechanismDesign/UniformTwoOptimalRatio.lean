/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalAuction
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoRevenueRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optimal revenue versus anonymous pricing for two uniform buyers

For two buyers with independent `U[0, 1]` values, `OPT` is the supremum of the expected sum of
payments over the admissible mechanisms of `IsUniformTwoAdmissible` (feasible, measurable,
Bayesian incentive-compatible, interim individually rational, integrable payments), and `AP` is the
supremum over nonnegative common prices of the expected posted-price receipt. Both suprema are
attained: `OPT = 5 / 12` (`uniformTwo_optimalRevenue`) and `AP = 2 / (3 * √3)`
(`uniformTwo_anonymousRevenue_isGreatest`). Both are positive, so the two ratios are
`OPT / AP = 5 * √3 / 8` and `AP / OPT = 8 / (5 * √3)`, and `AP < OPT`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous
pricing”, *Games and Economic Behavior* 118 (2019), §2; Myerson, “Optimal auction design”,
*Mathematics of Operations Research* 6 (1981), §§4–6. The uniform instance is an exercise.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **`OPT = 5 / 12` for two uniform buyers.** For two buyers with independent values uniform on
`[0, 1]`, the supremum of the expected total payment (the sum of both buyers' payments) over the
admissible mechanisms of `IsUniformTwoAdmissible` equals `5 / 12`. -/
theorem uniformTwo_sSup_optimal :
    sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} =
      5 / 12 :=
  uniformTwo_optimalRevenue.csSup_eq

/-- **`AP = 2 / (3 * √3)` for two uniform buyers.** For two buyers with independent values
uniform on `[0, 1]`, the supremum over nonnegative common prices of the expected
`anonymousReceipt` (the seller collects the price once when some value is at least the price)
equals `2 / (3 * √3)`. -/
theorem uniformTwo_sSup_anonymous :
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) = 2 / (3 * √3) :=
  uniformTwo_anonymousRevenue_isGreatest.csSup_eq

/-- **`OPT ≠ 0` and `AP ≠ 0` for two uniform buyers.** For two buyers with independent values
uniform on `[0, 1]`, neither the supremum of the expected total payment over admissible mechanisms
nor the supremum of the expected common-price receipt over nonnegative prices is `0`. -/
theorem uniformTwo_sSup_optimal_ne_zero_and_sSup_anonymous_ne_zero :
    sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} ≠ 0 ∧
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) ≠ 0 := by
  rw [uniformTwo_sSup_optimal, uniformTwo_sSup_anonymous]
  exact ⟨by norm_num, by positivity⟩

/-- **`AP < OPT` for two uniform buyers.** For two buyers with independent values uniform on
`[0, 1]`, the supremum of the expected common-price receipt over nonnegative prices is strictly
less than the supremum of the expected total payment over admissible mechanisms. -/
theorem uniformTwo_sSup_anonymous_lt_sSup_optimal :
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) <
    sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} := by
  rw [uniformTwo_sSup_optimal, uniformTwo_sSup_anonymous]
  exact two_div_three_mul_sqrt_three_lt_five_twelfths

/-- **`OPT / AP = 5 * √3 / 8` for two uniform buyers.** For two buyers with independent values
uniform on `[0, 1]`, the supremum of the expected total payment over admissible mechanisms divided
by the supremum of the expected common-price receipt over nonnegative prices is `5 * √3 / 8`. -/
theorem uniformTwo_sSup_optimal_div_sSup_anonymous :
    sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} /
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) = 5 * √3 / 8 := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [uniformTwo_sSup_optimal, uniformTwo_sSup_anonymous]
  field_simp
  ring

/-- **`AP / OPT = 8 / (5 * √3)` for two uniform buyers.** For two buyers with independent values
uniform on `[0, 1]`, the supremum of the expected common-price receipt over nonnegative prices
divided by the supremum of the expected total payment over admissible mechanisms is
`8 / (5 * √3)`. -/
theorem uniformTwo_sSup_anonymous_div_sSup_optimal :
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) /
    sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} =
      8 / (5 * √3) := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [uniformTwo_sSup_optimal, uniformTwo_sSup_anonymous]
  field_simp
  ring

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
