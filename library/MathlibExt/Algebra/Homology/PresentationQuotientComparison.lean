/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationMorphismLift
public import MathlibExt.Algebra.Homology.PresentationObstructionSourceNaturality

/-!
# Correction cokernels depend on the quotient map

Two presentation maps with the same quotient component differ by a correction
that is killed in the original correction cokernel. Projective middle objects
therefore give choice-independent contravariant maps for every quotient-object
morphism. Their identity and composition laws produce obstruction isomorphisms
from quotient isomorphisms without requiring isomorphic presentations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T W : ShortComplex D} {U V : D} (B : U ⟶ V)

/-- The complete obstruction map is independent of the presentation lift of a quotient morphism. -/
theorem presentationObstructionPullback_eq_of_quotient (hT : T.ShortExact)
    (s t : S ⟶ T) (h₃ : s.τ₃ = t.τ₃) :
    presentationObstructionPullback B s = presentationObstructionPullback B t := by
  obtain ⟨a, ha₂, ha₁⟩ := S.presentationMaps_same_quotient_difference T hT s t h₃
  apply (cancel_epi (cokernel.π (T.presentationCorrectionMap B))).1
  rw [presentationObstructionPullback_π, presentationObstructionPullback_π]
  apply ModuleCat.hom_ext
  ext k
  change (cokernel.π (S.presentationCorrectionMap B)) (s.τ₁ ≫ k) =
    (cokernel.π (S.presentationCorrectionMap B)) (t.τ₁ ≫ k)
  apply sub_eq_zero.mp
  rw [← map_sub, ← Preadditive.sub_comp, ← ha₁, Category.assoc]
  change (S.presentationCorrectionMap B ≫ cokernel.π (S.presentationCorrectionMap B))
    (a ≫ k) = 0
  rw [cokernel.condition]
  rfl

/-- A quotient morphism gives its canonical correction-cokernel pullback by projective lifting. -/
def projectivePresentationQuotientPullback [Projective S.X₂] (hT : T.ShortExact)
    (q : S.X₃ ⟶ T.X₃) :
    cokernel (T.presentationCorrectionMap B) ⟶ cokernel (S.presentationCorrectionMap B) :=
  presentationObstructionPullback B (S.projectivePresentationMapLift T hT q)

/-- Every actual presentation lift computes the same quotient pullback. -/
theorem projectivePresentationQuotientPullback_eq [Projective S.X₂] (hT : T.ShortExact)
    (q : S.X₃ ⟶ T.X₃) (s : S ⟶ T) (hs : s.τ₃ = q) :
    projectivePresentationQuotientPullback B hT q = presentationObstructionPullback B s := by
  apply presentationObstructionPullback_eq_of_quotient B hT
  rw [projectivePresentationMapLift_τ₃, hs]

/-- The identity quotient map gives the identity correction-cokernel map. -/
@[simp]
theorem projectivePresentationQuotientPullback_id [Projective S.X₂] (hS : S.ShortExact) :
    projectivePresentationQuotientPullback B hS (𝟙 S.X₃) = 𝟙 _ := by
  rw [projectivePresentationQuotientPullback_eq B hS (𝟙 S.X₃) (𝟙 S) (by rfl),
    presentationObstructionPullback_id]

/-- Composition of quotient maps reverses composition of their canonical obstruction maps. -/
@[reassoc]
theorem projectivePresentationQuotientPullback_comp [Projective S.X₂] [Projective T.X₂]
    (hT : T.ShortExact) (hW : W.ShortExact) (q : S.X₃ ⟶ T.X₃) (r : T.X₃ ⟶ W.X₃) :
    projectivePresentationQuotientPullback B hW (q ≫ r) =
      projectivePresentationQuotientPullback B hW r ≫
        projectivePresentationQuotientPullback B hT q := by
  let s := S.projectivePresentationMapLift T hT q
  let t := T.projectivePresentationMapLift W hW r
  have h₃ : (s ≫ t).τ₃ = q ≫ r := by
    change s.τ₃ ≫ t.τ₃ = q ≫ r
    rw [projectivePresentationMapLift_τ₃, projectivePresentationMapLift_τ₃]
  calc
    projectivePresentationQuotientPullback B hW (q ≫ r) =
        presentationObstructionPullback B (s ≫ t) :=
      projectivePresentationQuotientPullback_eq B hW (q ≫ r) (s ≫ t) h₃
    _ = presentationObstructionPullback B t ≫ presentationObstructionPullback B s :=
      presentationObstructionPullback_comp B s t
    _ = _ := rfl

/-- Isomorphic quotient objects give obstruction isomorphisms for distinct projective
presentations. -/
def projectivePresentationQuotientIso [Projective S.X₂] [Projective T.X₂]
    (hS : S.ShortExact) (hT : T.ShortExact) (e : S.X₃ ≅ T.X₃) :
    cokernel (T.presentationCorrectionMap B) ≅ cokernel (S.presentationCorrectionMap B) where
  hom := projectivePresentationQuotientPullback B hT e.hom
  inv := projectivePresentationQuotientPullback B hS e.inv
  hom_inv_id := by
    rw [← projectivePresentationQuotientPullback_comp, Iso.inv_hom_id,
      projectivePresentationQuotientPullback_id]
  inv_hom_id := by
    rw [← projectivePresentationQuotientPullback_comp, Iso.hom_inv_id,
      projectivePresentationQuotientPullback_id]

end CategoryTheory.ShortComplex
