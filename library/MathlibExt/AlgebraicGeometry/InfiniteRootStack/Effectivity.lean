/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Gluing

/-!
# Effective descent of compatible families

Compatible families in a supplied tower of finite root stacks form an fppf stack in groupoids
over the base scheme. For every fppf cover, restriction to descent data is an equivalence.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open DenominatorRootStacks DeligneFaltingsSheaves FiniteRootTowers EtaleMonoidInverseImage
open Pseudofunctor

universe v u
variable {X : Scheme.{u}} [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} {K : GlobalTower I D R} {ι : Type v} {U : Over X} {V : ι → Over X}
  {p : ∀ i, V i ⟶ U} {P : (familyPseudo K).DescentData p}
  (G : LevelGluing P) (hp : Sieve.ofArrows V p ∈ (Scheme.fppfTopology.over X) U)

namespace LevelGluing

/-- The base-change square carries the restriction of the glued link to the local link. -/
lemma link_eq_local (i : ι) {n m : Exponent} (h : n.val ∣ m.val) :
    ((baseChange K (p i).op.toLoc).app n).map (G.globalLink hp h) ≫
      ((baseChange K (p i).op.toLoc).square h).hom.app (G.obj m) = (G.localFamily i).link h := by
  erw [G.globalLink_spec hp h i]
  exact G.localLink_spec i h

/-- The family glued from its finite components and the descended links. -/
def family : (stackDiagram K U).Family where
  obj := G.obj
  link := G.globalLink hp
  unit n := by
    apply level_ext (R := R) hp n
    intro i
    let L := baseChange K (p i).op.toLoc
    change (L.app n).map _ = (L.app n).map (𝟙 _)
    rw [Functor.map_comp, ← L.unit, ← Category.assoc, G.link_eq_local hp,
      CategoryTheory.Functor.map_id]
    exact (G.localFamily i).unit n
  comp {n m k} h j := by
    apply level_ext (R := R) hp n
    intro i
    let L := baseChange K (p i).op.toLoc
    change (L.app n).map _ = (L.app n).map _
    apply (cancel_mono ((L.square (dvd_trans h j)).hom.app (G.obj k))).mp
    have nat := (L.square h).hom.naturality (G.globalLink hp j)
    dsimp only [Functor.comp_map] at nat
    rw [G.link_eq_local hp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← L.comp, reassoc_of% nat, ← Category.assoc, G.link_eq_local hp, ← Functor.map_comp_assoc,
      G.link_eq_local hp]
    exact (G.localFamily i).comp h j

/-- The original descent datum is induced by the glued family. -/
def effectiveIso : ((familyPseudo K).toDescentData p).obj (G.family hp) ≅ P := by
  refine DescentData.isoMk (fun i ↦ FamilyDiagram.familyIso (G.localIso i) ?_) ?_
  · intro n m h
    change _ = (((baseChange K (p i).op.toLoc).app n).map (G.globalLink hp h) ≫
      ((baseChange K (p i).op.toLoc).square h).hom.app (G.obj m)) ≫ _
    erw [G.link_eq_local hp i h]
    exact (G.localFamilyIso i).hom.comm h
  · intro Y q i j a b ha hb
    apply FamilyDiagram.Arrow.ext
    funext n
    exact (G.iso n).hom.comm q a b ha hb

end LevelGluing

include hp in
/-- Descent is effective for the family pseudofunctor over any fppf cover. -/
lemma familyDescentEquivalence : ((familyPseudo K).toDescentData p).IsEquivalence := by
  let ff := familyDescentFullyFaithful K hp
  refine ⟨ff.faithful, ff.full, ⟨fun P ↦ ?_⟩⟩
  have levelEquiv (n : Exponent) : ((R n).stack.toPseudofunctor.toDescentData p).IsEquivalence :=
    (R n).stack.toPseudofunctor.isEquivalence_toDescentData p hp
  let G : LevelGluing P :=
    { obj n := ((R n).stack.toPseudofunctor.toDescentData p).objPreimage (levelDatum K P n)
      iso n := ((R n).stack.toPseudofunctor.toDescentData p).objObjPreimageIso (levelDatum K P n) }
  exact ⟨G.family hp, ⟨G.effectiveIso hp⟩⟩

/-- The fppf stack of compatible families in the supplied finite stacks. -/
def familyStack (K : GlobalTower I D R) : GeneralStackGeometry.RelativeStack X where
  toPseudofunctor := familyPseudo K
  isGroupoid T := by
    have stages (n : Exponent) : IsGroupoid ((stackDiagram K T).cat n) := (R n).stack.isGroupoid T
    exact FamilyDiagram.familyIsGroupoid
  isStack := IsStack.of_isStackFor fun T S hS ↦ ⟨familyDescentEquivalence (K := K)
    (p := fun f : S.arrows.category ↦ f.obj.hom) (by rwa [Sieve.ofArrows_category])⟩

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
