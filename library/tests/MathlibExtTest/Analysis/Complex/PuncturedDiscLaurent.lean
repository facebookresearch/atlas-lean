/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PuncturedDiscLaurent
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tests for `MathlibExt.Analysis.Complex.PuncturedDiscLaurent`
-/

set_option autoImplicit false

@[expose] public section

#check @LaurentSeries.ConvergesOnPuncturedUnitDisc
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.summable_norm
#check @LaurentSeries.convergesOnPuncturedUnitDisc_iff_summable
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.add
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.neg
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.sub
#check @LaurentSeries.convergesOnPuncturedUnitDisc_single
#check @LaurentSeries.tsum_coeff_single_mul_zpow
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.eq_zero_of_tsum_eq_zero
#check @LaurentSeries.ConvergesOnPuncturedUnitDisc.ext_of_tsum_eq

#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.summable_norm
#print axioms LaurentSeries.convergesOnPuncturedUnitDisc_iff_summable
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.add
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.neg
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.sub
#print axioms LaurentSeries.convergesOnPuncturedUnitDisc_single
#print axioms LaurentSeries.tsum_coeff_single_mul_zpow
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.eq_zero_of_tsum_eq_zero
#print axioms LaurentSeries.ConvergesOnPuncturedUnitDisc.ext_of_tsum_eq

/-- The geometric series `∑_{n ≥ 0} wⁿ`, as a Laurent series, has sum `(1 - w)⁻¹` for
`‖w‖ < 1`. -/
private theorem hasSum_geometric_laurent {w : ℂ} (hw1 : ‖w‖ < 1) :
    HasSum (fun n : ℤ =>
      ((PowerSeries.mk fun _ => (1 : ℂ) : PowerSeries ℂ) : LaurentSeries ℂ).coeff n * w ^ n)
      (1 - w)⁻¹ := by
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff fun n hn => ?_).mp ?_
  · have hn0 : n < 0 := by
      by_contra h
      exact hn ⟨n.toNat, by omega⟩
    simp [PowerSeries.coeff_coe, hn0]
  · refine (hasSum_geometric_of_norm_lt_one hw1).congr_fun fun k => ?_
    simp [PowerSeries.coeff_coe]

/-- The geometric series (infinite support) converges on the punctured unit disc. -/
example : LaurentSeries.ConvergesOnPuncturedUnitDisc
    ((PowerSeries.mk fun _ => (1 : ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) :=
  LaurentSeries.convergesOnPuncturedUnitDisc_iff_summable.mpr fun _ _ hw1 =>
    (hasSum_geometric_laurent hw1).summable

/-- The sum of the geometric series at `w` is `(1 - w)⁻¹`. -/
example {w : ℂ} (hw1 : ‖w‖ < 1) :
    ∑' n : ℤ, ((PowerSeries.mk fun _ => (1 : ℂ) : PowerSeries ℂ) : LaurentSeries ℂ).coeff n *
      w ^ n = (1 - w)⁻¹ :=
  (hasSum_geometric_laurent hw1).tsum_eq

/-- A monomial `c wⁿ` vanishing on the punctured unit disc has `c = 0`. -/
example (c : ℂ) (n₀ : ℤ) (h : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → c * w ^ n₀ = 0) : c = 0 := by
  have := (LaurentSeries.convergesOnPuncturedUnitDisc_single n₀ c).eq_zero_of_tsum_eq_zero
    fun w hw0 hw1 => by rw [LaurentSeries.tsum_coeff_single_mul_zpow]; exact h w hw0 hw1
  simpa using congrArg (fun A : LaurentSeries ℂ => A.coeff n₀) this
