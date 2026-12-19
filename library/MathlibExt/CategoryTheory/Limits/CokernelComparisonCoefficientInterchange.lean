/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonCoefficientNaturality

/-!
# Actual coefficient-transformation interchange on native cokernel comparisons

For τ:F→G,υ:G→H and an original arrow f, native cokernel maps of the
composite coefficients equal their actual two-step composition. Their comparison
squares are compatible with original coefficient composition and preserve the
opposite κ direction coker(Ff)→F(coker f). Original component equations and
native projections supply the result; no expected cokernel model or functor
exactness, preservation or comparison-outcome field is introduced.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G H : C ⥤ D)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  (τ : F ⟶ G) (υ : G ⟶ H) {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)] [HasCokernel (H.map f)]

/-- **Actual coefficient cokernel maps respect original transformation composition.**
For τ,υ and f, the original composite components τ_X;υ_X,τ_Y;υ_Y
give one native cokernel.map. Precomposition by π(Ff) shows its original
value equals the two actual native cokernel maps composed, without desired
cokernel-map or coefficient comparison equations supplied as data.

Source: derived here.
-/
theorem cokernelMap_coefficient_comp :
    cokernel.map (F.map f) (H.map f) ((τ ≫ υ).app X) ((τ ≫ υ).app Y)
        ((τ ≫ υ).naturality f) =
      cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernel.map (G.map f) (H.map f) (υ.app X) (υ.app Y) (υ.naturality f) := by
  apply (cancel_epi (cokernel.π (F.map f))).mp
  simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc, NatTrans.comp_app]

/-- **The actual composite coefficient square retains the original native comparison chain.**
For τ,υ,f, the two native coefficient cokernel maps followed by κH equal
κF followed by τ_Q then υ_Q. Native comparison naturality and the
actual map-composition law above earn this three-step square, with original
objects and no expected target comparison outcome premise.

Source: derived here.
-/
theorem cokernelComparison_coefficient_comp :
    (cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernel.map (G.map f) (H.map f) (υ.app X) (υ.app Y) (υ.naturality f)) ≫
      cokernelComparison f H =
    cokernelComparison f F ≫ τ.app (cokernel f) ≫ υ.app (cokernel f) := by
  rw [← cokernelMap_coefficient_comp F G H τ υ f]
  simpa only [NatTrans.comp_app, Category.assoc] using
    (cokernelComparison_natTrans F H (τ ≫ υ) f).symm

end CategoryTheory.Limits.WeightedKernel
