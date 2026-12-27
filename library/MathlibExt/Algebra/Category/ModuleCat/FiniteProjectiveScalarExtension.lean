/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveRestrictedTensorLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Limits and exactness under finite projective scalar extension

Let f : R → S be a homomorphism of commutative rings. If S is finite
projective as an R-module via f, scalar extension X ↦ S ⊗_R X
preserves products, limits, finite colimits, and homology.

The product comparison sends s ⊗ (x_i) to (s ⊗ x_i)_i.
Its forward map commutes with each product projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uS v w

namespace ModuleCat.FiniteProjectiveScalarExtension

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (f : R →+* S)

/-- The R-module underlying S, with scalar action determined by f. -/
abbrev scalarModule : ModuleCat.{uS} R :=
  (ModuleCat.restrictScalars.{uS} f).obj (ModuleCat.of S S)

/-- Scalar extension is naturally isomorphic to tensoring with the restricted coefficient S. -/
def tensorNatIso :
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) ≅
      ModuleCat.TensorRestriction.functorForMap.{uR, uS, uS, v} f (ModuleCat.of S S) :=
  NatIso.ofComponents (fun X => by
    letI : Algebra R S := f.toAlgebra
    exact Iso.refl _) (by
    intro X Y g
    apply ModuleCat.ExtendScalars.hom_ext (f := f) (M := X)
    intro x
    rfl)

/-- Scalar extension is an additive functor. -/
instance additive : (ModuleCat.extendScalars f :
    ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S).Additive :=
  Functor.additive_of_iso (tensorNatIso f).symm

variable [Module.Finite R (scalarModule f)] [Module.Projective R (scalarModule f)]

/-- Finite projectivity of S over R implies that scalar extension preserves finite limits. -/
instance preservesFiniteLimits : PreservesFiniteLimits
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) := by
  letI : PreservesFiniteLimits
      (ModuleCat.TensorRestriction.functorForMap.{uR, uS, uS, v} f (ModuleCat.of S S)) :=
    FiniteProjectiveRestrictedTensorLimits.preservesFiniteLimits.{uR, uS, uS, v, 0}
      f (ModuleCat.of S S)
  exact preservesFiniteLimits_of_natIso (tensorNatIso.{uR, uS, v} f).symm

instance preservesFiniteColimits : PreservesFiniteColimits
    (ModuleCat.extendScalars f : ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S) := by
  letI : PreservesFiniteColimits
      (ModuleCat.TensorRestriction.functorForMap.{uR, uS, uS, v} f (ModuleCat.of S S)) :=
    FiniteProjectiveRestrictedTensorLimits.preservesFiniteColimits.{uR, uS, uS, v, 0}
      f (ModuleCat.of S S)
  exact preservesFiniteColimits_of_natIso (tensorNatIso.{uR, uS, v} f).symm

/-- Scalar extension preserves homology. -/
instance preservesHomology : (ModuleCat.extendScalars f :
    ModuleCat.{v} R ⥤ ModuleCat.{max uS v} S).PreservesHomology := inferInstance

/-- Scalar extension preserves limits of the stated indexing size. -/
instance preservesLimits : PreservesLimitsOfSize.{w, w}
    (ModuleCat.extendScalars f : ModuleCat.{max w v} R ⥤ ModuleCat.{max uS w v} S) := by
  letI : PreservesLimitsOfSize.{w, w}
      (ModuleCat.TensorRestriction.functorForMap.{uR, uS, uS, max w v} f (ModuleCat.of S S)) :=
    FiniteProjectiveRestrictedTensorLimits.preservesLimits.{uR, uS, uS, v, w}
      f (ModuleCat.of S S)
  exact preservesLimits_of_natIso (tensorNatIso.{uR, uS, max w v} f).symm

variable {ι : Type w} (X : ι → ModuleCat.{max w v} R)

/-- The S-linear isomorphism expressing preservation of the product by scalar extension. -/
def productIso :
    (ModuleCat.extendScalars.{uR, uS, max w v} f).obj (∏ᶜ X) ≅
      ∏ᶜ (fun i => (ModuleCat.extendScalars.{uR, uS, max w v} f).obj (X i)) := by
  let F := ModuleCat.extendScalars.{uR, uS, max w v} f
  letI : PreservesLimitsOfSize.{w, w} F := preservesLimits.{uR, uS, v, w} f
  exact PreservesProduct.iso F X

/-- The forward map is the canonical product comparison. -/
@[simp]
theorem productIso_hom : (productIso.{uR, uS, v, w} f X).hom =
    piComparison (ModuleCat.extendScalars.{uR, uS, max w v} f) X := rfl

/-- The scalar-extension product comparison commutes with each projection. -/
@[reassoc]
theorem productIso_projection (i : ι) :
    (productIso.{uR, uS, v, w} f X).hom ≫
      Pi.π (fun j => (ModuleCat.extendScalars.{uR, uS, max w v} f).obj (X j)) i =
        (ModuleCat.extendScalars.{uR, uS, max w v} f).map (Pi.π X i) := by
  rw [productIso_hom.{uR, uS, v, w}]
  exact piComparison_comp_π (ModuleCat.extendScalars.{uR, uS, max w v} f) X i

end ModuleCat.FiniteProjectiveScalarExtension
