/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Families

/-!
# Lifting compatible families through fibre equivalences

A levelwise fully faithful change of coordinates lifts arrows uniquely between chosen
representatives. If the level functors are equivalences, so is the induced functor on families.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots.FamilyDiagram

open _root_.CategoryTheory FiniteRootTowers

universe v u v' u'

variable {B : FamilyDiagram.{v, u}} {C : FamilyDiagram.{v', u'}} (L : Change B C)

/-- A levelwise fully faithful change is fully faithful on families. -/
def Change.fullyFaithful (d : ∀ n, (L.app n).FullyFaithful) : L.mapFamily.FullyFaithful where
  preimage {P Q} f := ⟨fun n ↦ (d n).preimage (f.app n), by
    intro n m h
    apply (d n).map_injective
    apply (cancel_mono ((L.square h).hom.app (Q.obj m))).mp
    have nat := (L.square h).hom.naturality ((d m).preimage (f.app m))
    dsimp only [Functor.comp_map] at nat
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, nat,
      (d m).map_preimage (f.app m), (d n).map_preimage (f.app n)]
    exact (f.comm h).trans (Category.assoc _ _ _)⟩
  map_preimage f := Arrow.ext (funext fun n ↦ (d n).map_preimage (f.app n))
  preimage_map f := Arrow.ext (funext fun n ↦ (d n).preimage_map (f.app n))

variable {x : ∀ n, C.cat n} (Q : C.Family) (e : ∀ n, x n ≅ Q.obj n)

/-- Conjugating every link by component isomorphisms changes the representatives of a family. -/
def Family.relabel : C.Family where
  obj := x
  link {n m} h := (e n).hom ≫ Q.link h ≫ (C.res h).map (e m).inv
  unit n := by
    have nat := (C.unit n).hom.naturality (e n).inv
    dsimp only [Functor.id_map] at nat
    simp only [Category.assoc, nat, reassoc_of% (Q.unit n), Iso.hom_inv_id]
  comp {n m k} h j := by
    have nat := (C.comp h j).hom.naturality (e k).inv
    dsimp only [Functor.comp_map] at nat
    have cancel := ((C.res h).mapIso (e m)).inv_hom_id
    dsimp only [Functor.mapIso_inv, Functor.mapIso_hom] at cancel
    simp only [Functor.map_comp, Category.assoc, reassoc_of% cancel, nat,
      reassoc_of% (Q.comp h j)]

namespace Change

variable (d : ∀ n, (L.app n).FullyFaithful) (y : ∀ n, B.cat n)
  (s : ∀ n, (L.app n).obj (y n) ≅ Q.obj n)

/-- The unique finite-stage map representing a prescribed link in new coordinates. -/
def liftLink {n m : Exponent} (h : n.val ∣ m.val) : y n ⟶ (B.res h).obj (y m) :=
  (d n).preimage ((Q.relabel s).link h ≫ (L.square h).inv.app (y m))

/-- The lifted link becomes the prescribed link in the new representatives. -/
lemma liftLink_spec {n m : Exponent} (h : n.val ∣ m.val) :
    (L.app n).map (L.liftLink Q d y s h) ≫ (L.square h).hom.app (y m) = (Q.relabel s).link h := by
  exact ((L.square h).app (y m)).eq_comp_inv.mp ((d n).map_preimage _)

/-- With chosen representatives at each level, full faithfulness lifts the family equations. -/
def liftFamily : B.Family where
  obj := y
  link h := L.liftLink Q d y s h
  unit n := by
    apply (d n).map_injective
    rw [Functor.map_comp, ← L.unit, ← Category.assoc, L.liftLink_spec,
      CategoryTheory.Functor.map_id]
    exact (Q.relabel s).unit n
  comp {n m k} h j := by
    apply (d n).map_injective
    apply (cancel_mono ((L.square (dvd_trans h j)).hom.app (y k))).mp
    have nat := (L.square h).hom.naturality (L.liftLink Q d y s j)
    dsimp only [Functor.comp_map] at nat
    rw [L.liftLink_spec, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← L.comp, reassoc_of% nat, ← Category.assoc, L.liftLink_spec, ← Functor.map_comp_assoc,
      L.liftLink_spec]
    exact (Q.relabel s).comp h j

/-- The component identifications exhibit the lifted family as a preimage. -/
def liftIso : L.mapFamily.obj (L.liftFamily Q d y s) ≅ Q :=
  familyIso s fun {n m} h ↦ by
    dsimp only [mapFamily, send, liftFamily]
    rw [L.liftLink_spec Q d y s h]
    dsimp only [Family.relabel]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, (s m).inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- Levelwise category equivalences induce an equivalence of compatible families. -/
def equivalence [∀ n, (L.app n).IsEquivalence] : B.Family ≌ C.Family := by
  let ff := fun n ↦ (L.app n).asEquivalence.fullyFaithfulFunctor
  have h : L.mapFamily.IsEquivalence :=
    { full := (L.fullyFaithful ff).full
      faithful := (L.fullyFaithful ff).faithful
      essSurj := ⟨fun P ↦
        let y := fun n ↦ (L.app n).objPreimage (P.obj n)
        let s := fun n ↦ (L.app n).objObjPreimageIso (P.obj n)
        ⟨L.liftFamily P ff y s, ⟨L.liftIso P ff y s⟩⟩⟩ }
  exact L.mapFamily.asEquivalence

end Change
end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots.FamilyDiagram
