/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationQuotientCategory
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of quotient-object correction transport

Adding actual presentation lifts adds their induced correction-cokernel maps.
The independence theorem then gives additivity for quotient-object morphisms,
although their projective lifts were chosen independently. The canonical
contravariant functor is therefore additive on the native induced category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T : ShortComplex D} {U V : D} (B : U ⟶ V)

/-- Adding presentation maps adds their complete correction-cokernel pullbacks. -/
theorem presentationObstructionPullback_add (s t : S ⟶ T) :
    presentationObstructionPullback B (s + t) =
      presentationObstructionPullback B s + presentationObstructionPullback B t := by
  apply (cancel_epi (cokernel.π (T.presentationCorrectionMap B))).1
  rw [Preadditive.comp_add, presentationObstructionPullback_π,
    presentationObstructionPullback_π, presentationObstructionPullback_π]
  apply ModuleCat.hom_ext
  ext k
  change (cokernel.π (S.presentationCorrectionMap B)) ((s.τ₁ + t.τ₁) ≫ k) =
    (cokernel.π (S.presentationCorrectionMap B)) (s.τ₁ ≫ k) +
      (cokernel.π (S.presentationCorrectionMap B)) (t.τ₁ ≫ k)
  rw [Preadditive.add_comp, map_add]

/-- The zero presentation map has zero correction-cokernel pullback. -/
@[simp]
theorem presentationObstructionPullback_zero :
    presentationObstructionPullback B (0 : S ⟶ T) = 0 := by
  apply (cancel_epi (cokernel.π (T.presentationCorrectionMap B))).1
  rw [presentationObstructionPullback_π, comp_zero]
  apply ModuleCat.hom_ext
  ext k
  change (cokernel.π (S.presentationCorrectionMap B)) (0 ≫ k) = 0
  rw [zero_comp, map_zero]

/-- The canonical quotient transport adds independently chosen projective lifts. -/
theorem projectivePresentationQuotientPullback_add [Projective S.X₂] (hT : T.ShortExact)
    (q r : S.X₃ ⟶ T.X₃) :
    projectivePresentationQuotientPullback B hT (q + r) =
      projectivePresentationQuotientPullback B hT q +
        projectivePresentationQuotientPullback B hT r := by
  let s := S.projectivePresentationMapLift T hT q
  let t := S.projectivePresentationMapLift T hT r
  have h₃ : (s + t).τ₃ = q + r := by
    change s.τ₃ + t.τ₃ = q + r
    rw [projectivePresentationMapLift_τ₃, projectivePresentationMapLift_τ₃]
  rw [projectivePresentationQuotientPullback_eq B hT (q + r) (s + t) h₃,
    presentationObstructionPullback_add]
  rfl

/-- The zero quotient map gives zero canonical correction transport. -/
@[simp]
theorem projectivePresentationQuotientPullback_zero [Projective S.X₂] (hT : T.ShortExact) :
    projectivePresentationQuotientPullback B hT (0 : S.X₃ ⟶ T.X₃) = 0 := by
  rw [projectivePresentationQuotientPullback_eq B hT 0 (0 : S ⟶ T) (by rfl),
    presentationObstructionPullback_zero]

/-- The correction-cokernel functor is additive on arbitrary quotient-object morphisms. -/
instance projectivePresentationCorrectionFunctor_additive :
    (projectivePresentationCorrectionFunctor B).Additive where
  map_add := by
    intro P Q f g
    letI : Projective Q.unop.sequence.X₂ := Q.unop.middleProjective
    change projectivePresentationQuotientPullback B P.unop.shortExact
        (f.unop.hom + g.unop.hom) =
      projectivePresentationQuotientPullback B P.unop.shortExact f.unop.hom +
        projectivePresentationQuotientPullback B P.unop.shortExact g.unop.hom
    exact projectivePresentationQuotientPullback_add B P.unop.shortExact
      f.unop.hom g.unop.hom

end CategoryTheory.ShortComplex
