/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TestPresentationObstructionClass

/-!
# Contravariant transport of presentation obstructions

A morphism of presentations restricts kernel-valued Hom maps on both terms.
The two restrictions commute with the correction map and therefore induce a
native cokernel map. Its representative equation identifies the obstruction of
the actual pulled-back stage lift and retains the original presentation squares.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T W : ShortComplex D} {U V : D} (B : U ⟶ V)

/-- A presentation morphism induces the native cokernel map of the correction square. -/
def presentationObstructionPullback (s : S ⟶ T) :
    cokernel (T.presentationCorrectionMap B) ⟶ cokernel (S.presentationCorrectionMap B) :=
  cokernel.map (T.presentationCorrectionMap B) (S.presentationCorrectionMap B)
    (ModuleCat.ofHom (Linear.leftComp ℤ (kernel B) s.τ₂))
    (ModuleCat.ofHom (Linear.leftComp ℤ (kernel B) s.τ₁)) (by
      apply ModuleCat.hom_ext
      ext k
      change s.τ₁ ≫ (T.f ≫ k) = S.f ≫ (s.τ₂ ≫ k)
      rw [← Category.assoc, s.comm₁₂, Category.assoc])

/-- The pulled-back obstruction map retains the first presentation component on representatives. -/
@[reassoc]
theorem presentationObstructionPullback_π (s : S ⟶ T) :
    cokernel.π (T.presentationCorrectionMap B) ≫ presentationObstructionPullback B s =
      ModuleCat.ofHom (Linear.leftComp ℤ (kernel B) s.τ₁) ≫
        cokernel.π (S.presentationCorrectionMap B) :=
  cokernel.π_desc _ _ _

/-- The kernel restriction of a pulled-back stage lift is the original first-component
restriction. -/
theorem presentationKernelRestriction_pullback (s : S ⟶ T)
    (y : T.X₃ ⟶ V) (z : T.X₂ ⟶ U) (hz : z ≫ B = T.g ≫ y) :
    S.presentationKernelRestriction B (s.τ₃ ≫ y) (s.τ₂ ≫ z)
        (by rw [Category.assoc, hz, ← Category.assoc, s.comm₂₃, Category.assoc]) =
      s.τ₁ ≫ T.presentationKernelRestriction B y z hz := by
  apply (cancel_mono (kernel.ι B)).1
  rw [S.presentationKernelRestriction_ι, Category.assoc,
    T.presentationKernelRestriction_ι, ← Category.assoc, s.comm₁₂, Category.assoc]

/-- Native cokernel transport computes the class of the same pulled-back stage lift. -/
theorem presentationObstructionPullback_class (s : S ⟶ T)
    (y : T.X₃ ⟶ V) (z : T.X₂ ⟶ U) (hz : z ≫ B = T.g ≫ y) :
    presentationObstructionPullback B s (T.presentationObstructionClass B y z hz) =
      S.presentationObstructionClass B (s.τ₃ ≫ y) (s.τ₂ ≫ z)
        (by rw [Category.assoc, hz, ← Category.assoc, s.comm₂₃, Category.assoc]) := by
  change (cokernel.π (T.presentationCorrectionMap B) ≫
      presentationObstructionPullback B s) (T.presentationKernelRestriction B y z hz) = _
  rw [presentationObstructionPullback_π]
  change (cokernel.π (S.presentationCorrectionMap B))
      (s.τ₁ ≫ T.presentationKernelRestriction B y z hz) = _
  rw [presentationKernelRestriction_pullback]
  rfl

/-- A zero obstruction remains zero after an arbitrary presentation pullback. -/
theorem presentationObstructionClass_pullback_zero (s : S ⟶ T)
    (y : T.X₃ ⟶ V) (z : T.X₂ ⟶ U) (hz : z ≫ B = T.g ≫ y)
    (h : T.presentationObstructionClass B y z hz = 0) :
    S.presentationObstructionClass B (s.τ₃ ≫ y) (s.τ₂ ≫ z)
        (by rw [Category.assoc, hz, ← Category.assoc, s.comm₂₃, Category.assoc]) = 0 := by
  rw [← presentationObstructionPullback_class B s y z hz, h, map_zero]

/-- The identity presentation morphism gives the identity obstruction map. -/
@[simp]
theorem presentationObstructionPullback_id :
    presentationObstructionPullback B (𝟙 S) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (S.presentationCorrectionMap B))).1
  rw [presentationObstructionPullback_π, Category.comp_id]
  apply ModuleCat.hom_ext
  ext k
  change (cokernel.π (S.presentationCorrectionMap B)) (𝟙 S.X₁ ≫ k) =
    (cokernel.π (S.presentationCorrectionMap B)) k
  rw [Category.id_comp]

/-- Composition of presentations reverses composition of the complete obstruction maps. -/
@[reassoc]
theorem presentationObstructionPullback_comp (s : S ⟶ T) (t : T ⟶ W) :
    presentationObstructionPullback B (s ≫ t) =
      presentationObstructionPullback B t ≫ presentationObstructionPullback B s := by
  apply (cancel_epi (cokernel.π (W.presentationCorrectionMap B))).1
  rw [presentationObstructionPullback_π, ← Category.assoc,
    presentationObstructionPullback_π, Category.assoc, presentationObstructionPullback_π]
  apply ModuleCat.hom_ext
  ext k
  change (cokernel.π (S.presentationCorrectionMap B)) ((s.τ₁ ≫ t.τ₁) ≫ k) =
    (cokernel.π (S.presentationCorrectionMap B)) (s.τ₁ ≫ (t.τ₁ ≫ k))
  rw [Category.assoc]

end CategoryTheory.ShortComplex
