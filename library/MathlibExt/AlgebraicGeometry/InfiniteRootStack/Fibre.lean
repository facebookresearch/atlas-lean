/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Coordinates
public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.FamiliesEquivalence

/-!
# Identifying families in stack fibres with actual infinite roots

Passing from a compatible family of root arrows to the prescribed core only bundles the
already invertible arrows as isomorphisms. In particular it does not alter a projection.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

open _root_.CategoryTheory _root_.AlgebraicGeometry
open DenominatorRootStacks DeligneFaltingsSheaves FiniteRootTowers EtaleMonoidInverseImage

universe u

variable {X : Scheme.{u}} [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} (K : GlobalTower I D R) (T : Over X)

/-- Forget the bundling of the isomorphisms, keeping all the comparison arrows. -/
def fromRoots : InfiniteRoots I D (K.tower T) ⥤ (rootDiagram K T).Family where
  obj P :=
    { obj := P.of.root
      link := fun {_ _} h ↦ (P.of.comparison _ _ h).hom
      unit := P.of.identity
      comp := fun h j ↦ P.of.composition _ _ _ h j }
  map f := ⟨f.iso.hom.component, fun h ↦ f.iso.hom.naturality _ _ h⟩

/-- View a root-coordinate family as an object of the prescribed groupoid. -/
def toRoots : (rootDiagram K T).Family ⥤ InfiniteRoots I D (K.tower T) where
  obj P := ⟨{
    root := P.obj
    comparison := fun n m h ↦ asIso (show P.obj n ⟶ ((K.tower T).transition n m h).functor.obj
      (P.obj m) from P.link h)
    identity := P.unit
    composition := fun _ _ _ h j ↦ P.comp h j }⟩
  map f := ⟨asIso (show _ ⟶ _ from
    CompatibleRoot.Hom.mk f.app (fun _ _ h ↦ f.comm h))⟩
  map_id _ := Core.hom_ext (CompatibleRoot.Hom.ext (fun _ ↦ rfl))
  map_comp _ _ := Core.hom_ext (CompatibleRoot.Hom.ext (fun _ ↦ rfl))

/-- The native stack-coordinate family has precisely the prescribed infinite-root fibre. -/
def fibreEquivalence : (stackDiagram K T).Family ≌ InfiniteRoots I D (K.tower T) := by
  have levels (n : Exponent) : ((coordinateChange K T).app n).IsEquivalence :=
    (R n).fibre T |>.isEquivalence_functor
  refine ((coordinateChange K T).equivalence).trans
    (.mk (toRoots K T) (fromRoots K T) (Iso.refl _) ?_)
  refine NatIso.ofComponents (fun P ↦ ?_) ?_
  · refine asIso (show (toRoots K T).obj ((fromRoots K T).obj P) ⟶ P from
      ⟨asIso (show CompatibleRoot.Hom _ _ from
        ⟨fun n ↦ 𝟙 (P.of.root n), fun n m h ↦ by
          change 𝟙 _ ≫ (P.of.comparison n m h).hom = (P.of.comparison n m h).hom ≫
            ((K.tower T).transition n m h).functor.map (𝟙 (P.of.root m))
          rw [Category.id_comp, ((K.tower T).transition n m h).functor.map_id, Category.comp_id]⟩)⟩)
  · intro P Q f
    apply Core.hom_ext
    apply CompatibleRoot.Hom.ext
    intro n
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
