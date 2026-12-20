/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationObstruction
public import MathlibExt.Algebra.Homology.PresentationObstructionTargetNaturality

/-!
# Natural exact lift-obstruction rows

A target square maps the entire zero-cokernel lift domain into the new domain.
Projective stage lifts need not be chosen compatibly: their complete classes
are independent of those choices and therefore satisfy the same naturality
square. The resulting three component maps form morphisms of the exact Hom rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) [Projective S.X₂] {U V U' V' : D}
  (B : U ⟶ V) (B' : U' ⟶ V') (u : U ⟶ U') (v : V ⟶ V') (w : B ≫ v = u ≫ B')

/-- The original cokernel square transports the full kernel-valued lift domain. -/
def presentationLiftDomainMap : S.presentationLiftDomain B →ₗ[ℤ] S.presentationLiftDomain B' :=
  ((Linear.rightComp ℤ S.X₃ v).comp (S.presentationLiftDomain B).subtype).codRestrict _
    (fun y => by
      have h : y.val ≫ cokernel.π B = 0 := y.property
      have hc : cokernel.π B ≫ cokernel.map B B' u v w = v ≫ cokernel.π B' :=
        cokernel.π_desc _ _ _
      change (y.val ≫ v) ≫ cokernel.π B' = 0
      rw [Category.assoc, ← hc, ← Category.assoc, h, zero_comp])

/-- The full domain map retains the original target component on every representative. -/
@[simp]
theorem presentationLiftDomainMap_val (y : S.presentationLiftDomain B) :
    (S.presentationLiftDomainMap B B' u v w y).val = y.val ≫ v := rfl

/-- Actual quotient lifts commute with the full lift-domain map. -/
theorem presentationLiftIntoDomain_naturality (q : S.X₃ ⟶ U) :
    S.presentationLiftDomainMap B B' u v w (S.presentationLiftIntoDomain B q) =
      S.presentationLiftIntoDomain B' (q ≫ u) := by
  apply Subtype.ext
  change (q ≫ B) ≫ v = (q ≫ u) ≫ B'
  rw [Category.assoc, w, ← Category.assoc]

/-- Complete projective-presentation classes commute with target squares despite stage choices. -/
theorem projectivePresentationObstruction_naturality (y : S.presentationLiftDomain B) :
    S.presentationObstructionPushforward B B' u v w
        (S.projectivePresentationObstruction B y.val y.property) =
      S.projectivePresentationObstruction B' (S.presentationLiftDomainMap B B' u v w y).val
        (S.presentationLiftDomainMap B B' u v w y).property := by
  let z := S.projectivePresentationStageLift B y.val y.property
  have hz : z ≫ B = S.g ≫ y.val := S.projectivePresentationStageLift_comp B y.val y.property
  have hz' : (z ≫ u) ≫ B' = S.g ≫ (y.val ≫ v) := by
    rw [Category.assoc, ← w, ← Category.assoc, hz, Category.assoc]
  calc
    _ = S.presentationObstructionPushforward B B' u v w
        (S.presentationObstructionClass B y.val z hz) := by
      rw [S.projectivePresentationObstruction_eq_class B y.val y.property z hz]
    _ = S.presentationObstructionClass B' (y.val ≫ v) (z ≫ u) hz' :=
      S.presentationObstructionPushforward_class B B' u v w y.val z hz
    _ = _ := (S.projectivePresentationObstruction_eq_class B'
      (S.presentationLiftDomainMap B B' u v w y).val
      (S.presentationLiftDomainMap B B' u v w y).property (z ≫ u) hz').symm

/-- The complete obstruction linear maps form the original target naturality square. -/
theorem presentationObstructionLinearMap_naturality :
    (S.presentationObstructionPushforward B B' u v w).hom.comp
        (S.presentationObstructionLinearMap B) =
      (S.presentationObstructionLinearMap B').comp (S.presentationLiftDomainMap B B' u v w) := by
  ext y
  exact S.projectivePresentationObstruction_naturality B B' u v w y

/-- The three original target components define a morphism of the complete exact Hom rows. -/
def presentationLiftObstructionRowMap (hS : S.ShortExact) :
    S.presentationLiftObstructionRow B hS ⟶ S.presentationLiftObstructionRow B' hS where
  τ₁ := ModuleCat.ofHom (Linear.rightComp ℤ S.X₃ u)
  τ₂ := ModuleCat.ofHom (S.presentationLiftDomainMap B B' u v w)
  τ₃ := S.presentationObstructionPushforward B B' u v w
  comm₁₂ := by
    apply ModuleCat.hom_ext
    ext q
    exact (S.presentationLiftIntoDomain_naturality B B' u v w q).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    ext y
    exact (S.projectivePresentationObstruction_naturality B B' u v w y).symm

/-- The identity target square gives the identity of the full exact Hom row. -/
@[simp]
theorem presentationLiftObstructionRowMap_id (hS : S.ShortExact) :
    S.presentationLiftObstructionRowMap B B (𝟙 _) (𝟙 _) (by simp) hS = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    ext q
    change q ≫ 𝟙 _ = q
    rw [Category.comp_id]
  · apply ModuleCat.hom_ext
    ext y
    apply Subtype.ext
    change y.val ≫ 𝟙 _ = y.val
    rw [Category.comp_id]
  · exact S.presentationObstructionPushforward_id B

/-- Composing target squares composes the full exact Hom row morphisms. -/
@[reassoc]
theorem presentationLiftObstructionRowMap_comp (hS : S.ShortExact)
    {U'' V'' : D} (B'' : U'' ⟶ V'') (u' : U' ⟶ U'') (v' : V' ⟶ V'')
    (w' : B' ≫ v' = u' ≫ B'') :
    S.presentationLiftObstructionRowMap B B'' (u ≫ u') (v ≫ v')
        (by rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) hS =
      S.presentationLiftObstructionRowMap B B' u v w hS ≫
        S.presentationLiftObstructionRowMap B' B'' u' v' w' hS := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    ext q
    change q ≫ (u ≫ u') = (q ≫ u) ≫ u'
    rw [Category.assoc]
  · apply ModuleCat.hom_ext
    ext y
    apply Subtype.ext
    change y.val ≫ (v ≫ v') = (y.val ≫ v) ≫ v'
    rw [Category.assoc]
  · exact S.presentationObstructionPushforward_comp B B' u v w B'' u' v' w'

end CategoryTheory.ShortComplex
