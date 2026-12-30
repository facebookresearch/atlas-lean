/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Generators
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import MathlibExt.AlgebraicGeometry.SimplicialFormWedge

/-!
# Exterior multiplication on the simplicial model

For a simplicial commutative algebra over a commutative ring, the exterior product of two
one-forms in term coordinates is their ordered wedge. A simplicial de Rham model transports
this product to a natural pairing, hence to the levelwise relative tensor square.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

open _root_.CategoryTheory _root_.Opposite
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {n : SimplexCategoryᵒᵖ}

variable (M : SimplicialDRModel R)

/-- In a simplicial de Rham model over a simplicial commutative algebra, ordinary exterior
multiplication gives a natural bilinear pairing of one-forms into two-forms. -/
def pairing : Pairing (family M 1) (family M 1) (family M 2) where
  app n := (((exteriorPower.wedge (R.obj n) (Ω[R.obj n⁄k]) 1 1).comp
    (equiv M 1 n).toLinearMap).compl₂
    (equiv M 1 n).toLinearMap).compr₂ (equiv M 2 n).symm.toLinearMap
  natural {n m} f x y := by
    have hw (j) (a b : (family M 1).val.obj j) :
        (simplicialWedge M).app j (a ⊗ₜ[k] b) =
          (equiv M 2 j).symm (exteriorPower.wedge (R.obj j) (Ω[R.obj j⁄k]) 1 1
            (equiv M 1 j a) (equiv M 1 j b)) := by
      apply (equiv M 2 j).injective
      rw [LinearEquiv.apply_symm_apply]
      exact simplicialWedge_tmul M j a b
    have h := (simplicialWedge M).naturality_apply f (x ⊗ₜ[k] y)
    erw [Monoidal.tensorObj_map, ModuleCat.MonoidalCategory.tensorHom_tmul, hw, hw] at h
    exact h.symm

/-- For a simplicial de Rham model over a simplicial commutative algebra, exterior
multiplication maps the levelwise tensor square of one-forms to two-forms. -/
def project : ((family M 1).tensor (family M 1)).Hom (family M 2) :=
  Family.lift (pairing M)

/-- In a simplicial de Rham model over a simplicial commutative algebra, projection of a pure
tensor of one-forms is ordinary exterior multiplication in term coordinates. -/
theorem project_apply (x y : (family M 1).val.obj n) :
    equiv M 2 n ((project M).val.app n (((family M 1).tmul (family M 1)).app n x y)) =
      exteriorPower.wedge (R.obj n) (Ω[R.obj n⁄k]) 1 1 (equiv M 1 n x) (equiv M 1 n y) := by
  rw [project, Family.lift_tmul]
  exact LinearEquiv.apply_symm_apply (equiv M 2 n) _

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms
