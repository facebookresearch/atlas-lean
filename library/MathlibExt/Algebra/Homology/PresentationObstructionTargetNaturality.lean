/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TestPresentationObstructionClass

/-!
# Target squares for presentation-lift obstructions

A commuting square of target maps gives the native map between their kernels.
Postcomposition with that map commutes with presentation restriction and therefore
induces a map between the complete correction cokernels. Actual stage lifts and
zero obstruction classes transport through the original target square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) {U V U' V' : D} (B : U ⟶ V) (B' : U' ⟶ V')
  (u : U ⟶ U') (v : V ⟶ V') (w : B ≫ v = u ≫ B')

/-- A target square induces the native correction-cokernel map by its kernel map. -/
def presentationObstructionPushforward :
    cokernel (S.presentationCorrectionMap B) ⟶ cokernel (S.presentationCorrectionMap B') :=
  cokernel.map (S.presentationCorrectionMap B) (S.presentationCorrectionMap B')
    (ModuleCat.ofHom (Linear.rightComp ℤ S.X₂ (kernel.map B B' u v w)))
    (ModuleCat.ofHom (Linear.rightComp ℤ S.X₁ (kernel.map B B' u v w))) (by
      apply ModuleCat.hom_ext
      ext k
      change (S.f ≫ k) ≫ kernel.map B B' u v w =
        S.f ≫ (k ≫ kernel.map B B' u v w)
      rw [Category.assoc])

/-- The induced cokernel map retains postcomposition with the actual target-kernel map. -/
@[reassoc]
theorem presentationObstructionPushforward_π :
    cokernel.π (S.presentationCorrectionMap B) ≫
        S.presentationObstructionPushforward B B' u v w =
      ModuleCat.ofHom (Linear.rightComp ℤ S.X₁ (kernel.map B B' u v w)) ≫
        cokernel.π (S.presentationCorrectionMap B') :=
  cokernel.π_desc _ _ _

/-- Pushing forward an actual stage lift pushes forward its complete kernel restriction. -/
theorem presentationKernelRestriction_pushforward
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    S.presentationKernelRestriction B' (y ≫ v) (z ≫ u)
        (by rw [Category.assoc, ← w, ← Category.assoc, hz, Category.assoc]) =
      S.presentationKernelRestriction B y z hz ≫ kernel.map B B' u v w := by
  apply (cancel_mono (kernel.ι B')).1
  rw [S.presentationKernelRestriction_ι, Category.assoc, kernel.lift_ι,
    ← Category.assoc, S.presentationKernelRestriction_ι, Category.assoc]

/-- The induced cokernel map computes the obstruction of the same pushed-forward stage lift. -/
theorem presentationObstructionPushforward_class
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    S.presentationObstructionPushforward B B' u v w
        (S.presentationObstructionClass B y z hz) =
      S.presentationObstructionClass B' (y ≫ v) (z ≫ u)
        (by rw [Category.assoc, ← w, ← Category.assoc, hz, Category.assoc]) := by
  change (cokernel.π (S.presentationCorrectionMap B) ≫
      S.presentationObstructionPushforward B B' u v w)
        (S.presentationKernelRestriction B y z hz) = _
  rw [S.presentationObstructionPushforward_π]
  change (cokernel.π (S.presentationCorrectionMap B'))
      (S.presentationKernelRestriction B y z hz ≫ kernel.map B B' u v w) = _
  rw [S.presentationKernelRestriction_pushforward]
  rfl

/-- Every vanishing obstruction remains zero under an arbitrary commuting target square. -/
theorem presentationObstructionClass_pushforward_zero
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (h : S.presentationObstructionClass B y z hz = 0) :
    S.presentationObstructionClass B' (y ≫ v) (z ≫ u)
        (by rw [Category.assoc, ← w, ← Category.assoc, hz, Category.assoc]) = 0 := by
  rw [← S.presentationObstructionPushforward_class B B' u v w y z hz, h, map_zero]

/-- The transported zero class earns an actual lift in an actual short-exact presentation. -/
theorem presentationObstructionPushforward_lift (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (h : S.presentationObstructionClass B y z hz = 0) :
    ∃ q : S.X₃ ⟶ U', q ≫ B' = y ≫ v := by
  apply (S.presentationObstructionClass_lift_iff B' hS (y ≫ v) (z ≫ u)
    (by rw [Category.assoc, ← w, ← Category.assoc, hz, Category.assoc])).1
  exact S.presentationObstructionClass_pushforward_zero B B' u v w y z hz h

/-- The identity target square induces the identity obstruction map. -/
@[simp]
theorem presentationObstructionPushforward_id :
    S.presentationObstructionPushforward B B (𝟙 _) (𝟙 _) (by simp) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (S.presentationCorrectionMap B))).1
  rw [S.presentationObstructionPushforward_π, Category.comp_id]
  apply ModuleCat.hom_ext
  ext k
  have hm : kernel.map B B (𝟙 _) (𝟙 _) (by simp) = 𝟙 _ := by
    apply (cancel_mono (kernel.ι B)).1
    rw [kernel.lift_ι, Category.comp_id, Category.id_comp]
  change (cokernel.π (S.presentationCorrectionMap B))
      (k ≫ kernel.map B B (𝟙 _) (𝟙 _) (by simp)) =
    (cokernel.π (S.presentationCorrectionMap B)) k
  rw [hm, Category.comp_id]

/-- Composing target squares composes their complete obstruction maps. -/
@[reassoc]
theorem presentationObstructionPushforward_comp {U'' V'' : D} (B'' : U'' ⟶ V'')
    (u' : U' ⟶ U'') (v' : V' ⟶ V'') (w' : B' ≫ v' = u' ≫ B'') :
    S.presentationObstructionPushforward B B'' (u ≫ u') (v ≫ v')
        (by rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) =
      S.presentationObstructionPushforward B B' u v w ≫
        S.presentationObstructionPushforward B' B'' u' v' w' := by
  apply (cancel_epi (cokernel.π (S.presentationCorrectionMap B))).1
  rw [S.presentationObstructionPushforward_π, ← Category.assoc,
    S.presentationObstructionPushforward_π, Category.assoc,
    S.presentationObstructionPushforward_π]
  apply ModuleCat.hom_ext
  ext k
  have hm : kernel.map B B'' (u ≫ u') (v ≫ v')
      (by rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) =
      kernel.map B B' u v w ≫ kernel.map B' B'' u' v' w' := by
    apply (cancel_mono (kernel.ι B'')).1
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι,
      ← Category.assoc, kernel.lift_ι, Category.assoc]
  change (cokernel.π (S.presentationCorrectionMap B''))
      (k ≫ kernel.map B B'' (u ≫ u') (v ≫ v')
        (by rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc])) =
    (cokernel.π (S.presentationCorrectionMap B''))
      ((k ≫ kernel.map B B' u v w) ≫ kernel.map B' B'' u' v' w')
  rw [hm, ← Category.assoc]

end CategoryTheory.ShortComplex
