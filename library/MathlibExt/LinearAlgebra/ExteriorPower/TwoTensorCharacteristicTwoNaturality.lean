/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorCharacteristicTwoDiagonal

/-!
# Naturality of characteristic-two diagonal and alternating classes

Arbitrary module maps commute with the Frobenius-semilinear diagonal
classes and the symmetric wedge map. The comparison from the symmetric
quotient to the alternating tensor quotient is induced by the identity
on tensors. These squares preserve the original order of composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R] [CharP R 2]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]

/-- The Frobenius-semilinear diagonal is natural under every module map.

\(\overline{f\otimes f}\,d_M=d_N f\).

Source: derived here. -/
theorem twoTensorSymmetricDiagonal_naturality (f : M →ₗ[R] N) :
    (twoTensorSymmetricMap R f).comp (twoTensorSymmetricDiagonal R M) =
      (twoTensorSymmetricDiagonal R N).comp f := by
  apply LinearMap.ext
  intro x
  change (LinearMap.range (twoTensorUnshuffle R N)).mkQ
      (TensorProduct.map f f (x ⊗ₜ[R] x)) =
    (LinearMap.range (twoTensorUnshuffle R N)).mkQ (f x ⊗ₜ[R] f x)
  rw [TensorProduct.map_tmul]

/-- The symmetric wedge map commutes with every induced symmetric quotient map.

\(\mu_{\mathrm{sym},N}\,\overline{f\otimes f}=(\wedge^2f)\mu_{\mathrm{sym},M}\).

Source: derived here. -/
theorem twoTensorSymmetricWedgeDesc_naturality (f : M →ₗ[R] N) :
    (twoTensorSymmetricWedgeDesc R N).comp (twoTensorSymmetricMap R f) =
      (map 2 f).comp (twoTensorSymmetricWedgeDesc R M) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change twoTensorWedge R N (TensorProduct.map f f t) = map 2 f (twoTensorWedge R M t)
  exact (LinearMap.congr_fun (twoTensorWedge_naturality R M f) t).symm

/-- The symmetric quotient maps to the alternating quotient by the identity on tensors.

\(\gamma_M:(M\otimes M)/\operatorname{im}\delta_M\to(M\otimes M)/D_M\).

Source: derived here. -/
def twoTensorSymmetricToAlternating :
    ((M ⊗[R] M) ⧸ LinearMap.range (twoTensorUnshuffle R M)) →ₗ[R]
      ((M ⊗[R] M) ⧸ twoTensorDiagonalSpan R M) :=
  (LinearMap.range (twoTensorUnshuffle R M)).mapQ (twoTensorDiagonalSpan R M)
    (LinearMap.id : M ⊗[R] M →ₗ[R] M ⊗[R] M)
    (by simpa only [Submodule.comap_id] using range_unshuffle_le_diagonal_of_char_two R M)

/-- The comparison sends a tensor class to the class of the same tensor.

\(\gamma_M([t]_{\mathrm{sym}})=[t]_{\mathrm{alt}}\).

Source: derived here. -/
theorem twoTensorSymmetricToAlternating_mkQ (t : M ⊗[R] M) :
    twoTensorSymmetricToAlternating R
      ((LinearMap.range (twoTensorUnshuffle R M)).mkQ t) =
        (twoTensorDiagonalSpan R M).mkQ t := rfl

/-- The comparison of symmetric and alternating quotients is surjective.

\(\operatorname{Surjective}(\gamma_M)\).

Source: derived here. -/
theorem twoTensorSymmetricToAlternating_surjective :
    Function.Surjective (twoTensorSymmetricToAlternating R (M := M)) := by
  intro y
  refine Submodule.Quotient.induction_on (twoTensorDiagonalSpan R M) y ?_
  intro t
  exact ⟨(LinearMap.range (twoTensorUnshuffle R M)).mkQ t, rfl⟩

/-- Wedge on the symmetric quotient factors through the alternating quotient comparison.

\(\overline\mu_M\gamma_M=\mu_{\mathrm{sym},M}\).

Source: derived here. -/
theorem wedgeDesc_comp_symmetricToAlternating :
    (twoTensorWedgeDesc R M).comp (twoTensorSymmetricToAlternating R) =
      twoTensorSymmetricWedgeDesc R M := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  rfl

/-- The identity-induced comparison commutes with arbitrary module maps.

\(\overline{f\otimes f}_{\mathrm{alt}}\gamma_M=
\gamma_N\overline{f\otimes f}_{\mathrm{sym}}\).

Source: derived here. -/
theorem symmetricToAlternating_naturality (f : M →ₗ[R] N) :
    (twoTensorDiagonalQuotientMap R f).comp (twoTensorSymmetricToAlternating R) =
      (twoTensorSymmetricToAlternating R).comp (twoTensorSymmetricMap R f) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  rfl

end exteriorPower
