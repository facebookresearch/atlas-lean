/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RatFuncGenusExists

/-!
# Tests for the steps of Riemann–Roch made public in `RatFuncGenusExists`
-/

set_option autoImplicit false

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

-- The adèle space of a divisor modulo itself has dimension `0`.
example [IsCurveOver K F] (D : Divisor K F) :
    (Module.finrank K (adeleBdd D ⧸ (adeleBdd D).comap (adeleBdd D).subtype) : ℤ) = 0 := by
  rw [(finrank_adeleBdd_quotient (le_refl D)).2, sub_self]

-- With the genus in place of `γ`: `ℓ(D) - i(D) = deg D + 1 - g`, Riemann's theorem in index form.
example [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (hC : ConstantsAreBase K F) {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (D : Divisor K F) :
    (ell D : ℤ) - (indexOfSpecialty D : ℤ) = Divisor.degree D + 1 - (genusFF K F : ℤ) := by
  rw [(indexOfSpecialty_eq_of_genusReached h D).2, genusFF_eq_of_genusReached hC h]
  ring

-- The index of specialty of the zero divisor is the genus.
example [IsCurveOver K F] [Nonempty (Place K F)] (hC : ConstantsAreBase K F) {γ : ℤ}
    {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) :
    (indexOfSpecialty (0 : Divisor K F) : ℤ) = γ := by
  rw [← genusFF_eq_indexOfSpecialty]
  exact genusFF_eq_of_genusReached hC h

-- Duality gives `i(D) = ℓ(W - D)` for the divisor `W` of a nonzero Weil differential.
example [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {W : Divisor K F} {φ : Module.Dual K (adeleSpace K F)} (hφ : φ ∈ omegaSpace W) (hφ0 : φ ≠ 0)
    (hWmax : ∀ E : Divisor K F, φ ∈ omegaSpace E → E ≤ W) (D : Divisor K F) :
    ell (W - D) = indexOfSpecialty D := by
  rw [← finrank_omegaSpace_eq_indexOfSpecialty]
  exact (LinearEquiv.ofBijective _
    (residuePairing_bijective_of_rankOne_max (weilDifferentialRankOne_of_genusReached h)
      hφ hφ0 hWmax D)).finrank_eq

end AlgebraicCurve
