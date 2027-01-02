/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BrennanIntegrabilityDefs
import MathlibExt.Analysis.Complex.AreaTheoremTwoCoefficients
import MathlibExt.Analysis.Complex.InjectiveDerivInversePowerIntegral
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# A lower bound for Brennan's exponent

The supremum `B_Bre` of the universally admissible exponents exceeds `1711 / 500`.
-/

@[expose] public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open Complex.AreaTheoremTwoCoefficients (lintegral_image_eq_lintegral_norm_deriv_sq_mul)
open Complex.InjectiveDerivInversePowerIntegral (lintegral_norm_deriv_rpow_lt_top)

/-- The lower bound `B_Bre > 1711 / 500`, the decimal `3.422` written exactly.

Bertilsson's thesis states the range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalLowerBound : Prop :=
  B_Bre > ((1711 / 500 : ℝ) : EReal)

/-- The area integral of `|phi'| ^ p` over `Omega`, in terms of the inverse map from the disc. -/
private theorem exists_derivativePowerIntegral_eq {Omega : Set ℂ} {phi : ℂ → ℂ}
    (h : IsConformalEquivToUnitDisk Omega phi) (p : ℝ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧
      derivativePowerIntegral Omega phi p =
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv f z‖ ^ (2 - p)) := by
  obtain ⟨⟨hO, -, -⟩, hbij, hd⟩ := h
  have hdiff : DifferentiableOn ℂ phi Omega := fun z hz => (hd z hz).1.differentiableWithinAt
  have hfd : ∀ v ∈ Omega, HasDerivAt (Function.invFunOn phi Omega) (deriv phi v)⁻¹ (phi v) :=
    fun v hv => Complex.hasDerivAt_invFunOn hO hdiff hbij.injOn hv
  refine ⟨Function.invFunOn phi Omega, fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hbij.surjOn hz
    exact (hfd v hv).differentiableAt.differentiableWithinAt
  · rw [← Function.invFunOn_eq (hbij.surjOn hz), hzw, Function.invFunOn_eq (hbij.surjOn hw)]
  · rw [← hbij.image_eq, lintegral_image_eq_lintegral_norm_deriv_sq_mul hO.measurableSet
      (fun z hz => (hd z hz).1.hasDerivAt) hbij.injOn, derivativePowerIntegral]
    refine setLIntegral_congr_fun hO.measurableSet fun v hv => ?_
    have h1 : 0 < ‖deriv phi v‖ := norm_pos_iff.mpr (hd v hv).2
    rw [(hfd v hv).deriv, ← ENNReal.ofReal_mul (by positivity), norm_inv, inv_rpow h1.le,
      ← rpow_neg h1.le, ← rpow_natCast, ← rpow_add h1]
    change ENNReal.ofReal (‖deriv phi v‖ ^ p) = _
    congr 2
    push_cast
    ring

/--
The statement that `B_Bre > 1711 / 500`, a lower bound (`bertilssonHistoricalLowerBound`).

Bertilsson's thesis states the range `4 / 3 < q < 3.421`.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §7.3, p. 101.
-/
theorem bertilssonHistoricalLowerBound_holds : bertilssonHistoricalLowerBound := by
  have h : UniversalIntegrability (86 / 25) := by
    intro Omega phi hphi
    obtain ⟨f, hf, hinj, heq⟩ := exists_derivativePowerIntegral_eq hphi (86 / 25)
    rw [DerivativeIntegrable, heq, show (2 - 86 / 25 : ℝ) = -(36 / 25) by norm_num]
    exact lintegral_norm_deriv_rpow_lt_top hf hinj
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) (le_sSup ⟨86 / 25, h, rfl⟩)

end MathlibExt.Analysis.BrennanIntegrabilityWanted
