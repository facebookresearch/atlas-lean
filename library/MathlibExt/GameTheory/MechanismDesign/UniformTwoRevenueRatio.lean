/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.UniformTwoPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Posted price versus reserve auction for two uniform buyers

Two buyers have independent values uniform on `[0, 1]`; the profile law is the product of two
restrictions of Lebesgue measure to `[0, 1]`. Every revenue below is the integral of a realized
receipt against that law: `anonymousReceipt p` for a common posted price `p`, and
`reserveReceipt r` for the second-price auction with reserve `r`.

* The second-price auction without reserve earns `1 / 3`, the best common price `1 / √3` earns
  `2 / (3 * √3)`, and the best reserve `1 / 2` earns `5 / 12`; the order is strict
  (`uniformTwo_noReserve_lt_bestPrice`, `uniformTwo_bestPrice_lt_bestReserve`).
* The best reserve revenue over the best posted-price revenue is `5 * √3 / 8`, and the inverse
  ratio is `8 / (5 * √3)`, both for the attaining integrals
  (`uniformTwo_bestReserve_div_bestPrice`, `uniformTwo_bestPrice_div_bestReserve`) and for the
  suprema over all nonnegative prices and all real reserves
  (`uniformTwo_sSup_reserve_div_sSup_price`, `uniformTwo_sSup_price_div_sSup_reserve`).

The comparison is between two families of rules. That the best reserve auction is optimal among
all mechanisms is a separate statement, not used here.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous
pricing”, *Games and Economic Behavior* 118 (2019), §2; Myerson, “Optimal auction design”,
*Mathematics of Operations Research* 6 (1981), §§4–6. The uniform instance is an exercise.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- `1 / 3 < 2 / (3 * √3)`, that is `√3 < 2`. -/
theorem one_third_lt_two_div_three_mul_sqrt_three : (1 / 3 : ℝ) < 2 / (3 * √3) := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- `2 / (3 * √3) < 5 / 12`, that is `8 / 5 < √3`. -/
theorem two_div_three_mul_sqrt_three_lt_five_twelfths : 2 / (3 * √3) < (5 / 12 : ℝ) := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- **No reserve versus the optimal common price.** For two independent buyers with values
uniform on `[0, 1]`, the expected receipt with reserve `0` is strictly less than at the common
posted price `1 / √3`. -/
theorem uniformTwo_noReserve_lt_bestPrice :
    (∫ b, reserveReceipt 0 b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) <
      ∫ v, anonymousReceipt (1 / √3) v ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1) := by
  rw [show (∫ b, reserveReceipt 0 b ∂Measure.pi fun _ : Fin 2 =>
      volume.restrict (Icc (0 : ℝ) 1)) = 1 / 3 from uniformTwoReserveRevenue_zero,
    uniformTwo_anonymousRevenue_at_optimal_price]
  exact one_third_lt_two_div_three_mul_sqrt_three

/-- **Optimal common price versus the optimal reserve.** For two independent buyers with values
uniform on `[0, 1]`, the common posted price `1 / √3` earns strictly less in expectation than the
second-price auction with reserve `1 / 2`. -/
theorem uniformTwo_bestPrice_lt_bestReserve :
    (∫ v, anonymousReceipt (1 / √3) v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) <
      ∫ b, reserveReceipt (1 / 2) b ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1) := by
  rw [show (∫ b, reserveReceipt (1 / 2) b ∂Measure.pi fun _ : Fin 2 =>
      volume.restrict (Icc (0 : ℝ) 1)) = 5 / 12 from uniformTwoReserveRevenue_half,
    uniformTwo_anonymousRevenue_at_optimal_price]
  exact two_div_three_mul_sqrt_three_lt_five_twelfths

/-- **Ratio, reserve over price.** For two independent buyers with values uniform on `[0, 1]`,
expected revenue at the optimal reserve `1 / 2` divided by expected revenue at the optimal common
price `1 / √3` is `5 * √3 / 8`. -/
theorem uniformTwo_bestReserve_div_bestPrice :
    (∫ b, reserveReceipt (1 / 2) b ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) /
      (∫ v, anonymousReceipt (1 / √3) v ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = 5 * √3 / 8 := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [show (∫ b, reserveReceipt (1 / 2) b ∂Measure.pi fun _ : Fin 2 =>
      volume.restrict (Icc (0 : ℝ) 1)) = 5 / 12 from uniformTwoReserveRevenue_half,
    uniformTwo_anonymousRevenue_at_optimal_price]
  field_simp
  ring

/-- **Ratio, price over reserve.** For two independent buyers with values uniform on `[0, 1]`,
expected revenue at the optimal common price `1 / √3` divided by expected revenue at the optimal
reserve `1 / 2` is `8 / (5 * √3)`. -/
theorem uniformTwo_bestPrice_div_bestReserve :
    (∫ v, anonymousReceipt (1 / √3) v ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) /
      (∫ b, reserveReceipt (1 / 2) b ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = 8 / (5 * √3) := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [show (∫ b, reserveReceipt (1 / 2) b ∂Measure.pi fun _ : Fin 2 =>
      volume.restrict (Icc (0 : ℝ) 1)) = 5 / 12 from uniformTwoReserveRevenue_half,
    uniformTwo_anonymousRevenue_at_optimal_price]
  field_simp
  ring

/-- **Best reserve.** For two independent buyers with values uniform on `[0, 1]`, the greatest
expected receipt over all real reserves is `5 / 12`. -/
theorem uniformTwo_reserveRevenue_isGreatest :
    IsGreatest (range fun r : ℝ => ∫ b, reserveReceipt r b ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) (5 / 12) :=
  ⟨⟨1 / 2, uniformTwoReserveRevenue_half⟩, by
    rintro _ ⟨r, rfl⟩
    exact uniformTwoReserveRevenue_le r⟩

/-- **Ratio of the suprema, reserve over price.** For two independent buyers with values uniform
on `[0, 1]`, the supremum of expected receipts over all real reserves divided by the supremum
over all nonnegative common prices is `5 * √3 / 8`. -/
theorem uniformTwo_sSup_reserve_div_sSup_price :
    sSup (range fun r : ℝ => ∫ b, reserveReceipt r b ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) /
      sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) = 5 * √3 / 8 := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [uniformTwo_reserveRevenue_isGreatest.csSup_eq,
    uniformTwo_anonymousRevenue_isGreatest.csSup_eq]
  field_simp
  ring

/-- **Ratio of the suprema, price over reserve.** For two independent buyers with values uniform
on `[0, 1]`, the supremum of expected receipts over all nonnegative common prices divided by the
supremum over all real reserves is `8 / (5 * √3)`. -/
theorem uniformTwo_sSup_price_div_sSup_reserve :
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) /
      sSup (range fun r : ℝ => ∫ b, reserveReceipt r b ∂Measure.pi
        fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = 8 / (5 * √3) := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [uniformTwo_reserveRevenue_isGreatest.csSup_eq,
    uniformTwo_anonymousRevenue_isGreatest.csSup_eq]
  field_simp
  ring

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
