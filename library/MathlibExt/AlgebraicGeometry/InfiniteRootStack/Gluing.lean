/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Descent
public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.DescentComparison
public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.FamiliesEquivalence

/-!
# Gluing the transition maps of a descent datum

Given gluings at every finite level over an fppf cover, the transition links descend uniquely
to maps between the chosen global representatives.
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
  {p : ∀ i, V i ⟶ U}

/-- A simultaneous choice of the finite-level gluings of a family descent datum. -/
structure LevelGluing (P : (familyPseudo K).DescentData p) where
  /-- A global object of each finite stack. -/
  obj : ∀ n, (R n).stack.Fibre U
  /-- Identification of its canonical descent datum with the given component datum. -/
  iso : ∀ n, ((R n).stack.toPseudofunctor.toDescentData p).obj (obj n) ≅ levelDatum K P n

namespace LevelGluing
variable {P : (familyPseudo K).DescentData p} (G : LevelGluing P)

/-- The component of the chosen descent isomorphism over a member of the cover. -/
def localIso (i : ι) (n : Exponent) :
    (baseMap (R n).stack (p i).op.toLoc).obj (G.obj n) ≅ (P.obj i).obj n where
  hom := (G.iso n).hom.hom i
  inv := (G.iso n).inv.hom i
  hom_inv_id := congrArg (fun k ↦ k.hom i) (G.iso n).hom_inv_id
  inv_hom_id := congrArg (fun k ↦ k.hom i) (G.iso n).inv_hom_id

/-- The given local family rewritten on the pullbacks of the chosen global objects. -/
abbrev localFamily (i : ι) := (P.obj i).relabel (G.localIso i)

/-- The local change of representatives as an isomorphism of families. -/
def localFamilyIso (i : ι) : G.localFamily i ≅ P.obj i :=
  FamilyDiagram.familyIso (G.localIso i) fun {n m} h ↦ by
    dsimp only [localFamily, FamilyDiagram.Family.relabel]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- The overlap arrow in the new local representatives. -/
def overlap {Y : Over X} (q : Y ⟶ U) {i j : ι} (a : Y ⟶ V i) (b : Y ⟶ V j)
    (ha : a ≫ p i = q) (hb : b ≫ p j = q) :
    (baseChange K a.op.toLoc).mapFamily.obj (G.localFamily i) ⟶
      (baseChange K b.op.toLoc).mapFamily.obj (G.localFamily j) :=
  (baseChange K a.op.toLoc).mapFamily.map (G.localFamilyIso i).hom ≫ P.hom q a b ha hb ≫
    (baseChange K b.op.toLoc).mapFamily.map (G.localFamilyIso j).inv

/-- In a global representative, an overlap arrow is the canonical descent arrow at each level. -/
lemma overlap_app {Y : Over X} (q : Y ⟶ U) {i j : ι} (a : Y ⟶ V i) (b : Y ⟶ V j)
    (ha : a ≫ p i = q) (hb : b ≫ p j = q) (n : Exponent) :
    (G.overlap q a b ha hb).app n =
      (((R n).stack.toPseudofunctor.toDescentData p).obj (G.obj n)).hom q a b ha hb := by
  let B := baseMap (R n).stack b.op.toLoc
  let e := B.mapIso (G.localIso j n)
  change _ ≫ _ ≫ e.inv = _
  exact (Category.assoc _ _ _).symm.trans (e.comp_inv_eq.mpr ((G.iso n).hom.comm q a b ha hb))

/-- On a cover member, undo the transition's base-change comparison to get a map between
pullbacks of two global objects. -/
def localLink (i : ι) {n m : Exponent} (h : n.val ∣ m.val) :
    (baseMap (R n).stack (p i).op.toLoc).obj (G.obj n) ⟶
      (baseMap (R n).stack (p i).op.toLoc).obj ((component (K.transition n m h) U).obj (G.obj m)) :=
  (G.localFamily i).link h ≫ (baseSquare (K.transition n m h) (p i).op.toLoc).inv.app (G.obj m)

/-- Composing the local map with base change recovers the original link. -/
lemma localLink_spec (i : ι) {n m : Exponent} (h : n.val ∣ m.val) :
    G.localLink i h ≫ (baseSquare (K.transition n m h) (p i).op.toLoc).hom.app (G.obj m) =
      (G.localFamily i).link h :=
  ((baseSquare (K.transition n m h) (p i).op.toLoc).app _).eq_comp_inv.mp rfl

private lemma pulledLink {Y : Over X} {i : ι} (a : Y ⟶ V i) {n m : Exponent}
    (h : n.val ∣ m.val) :
    ((baseChange K a.op.toLoc).mapFamily.obj (G.localFamily i)).link h =
      (baseMap (R n).stack a.op.toLoc).map (G.localLink i h) ≫
        (iterSquare (K.transition n m h) (p i).op.toLoc a.op.toLoc (G.obj m)).hom := by
  dsimp only [FamilyDiagram.Change.mapFamily, FamilyDiagram.Change.send, baseChange, iterSquare,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [← G.localLink_spec i h, Functor.map_comp, Category.assoc]
  rfl

/-- The local transition maps define a morphism of canonical descent data. -/
def linkDatum {n m : Exponent} (h : n.val ∣ m.val) :
    ((R n).stack.toPseudofunctor.toDescentData p).obj (G.obj n) ⟶
      ((R n).stack.toPseudofunctor.toDescentData p).obj
        ((component (K.transition n m h) U).obj (G.obj m)) where
  hom i := G.localLink i h
  comm _ q i j a b ha hb := by
    let t := K.transition n m h
    let wj := iterSquare t (p j).op.toLoc b.op.toLoc (G.obj m)
    have w := (G.overlap q a b ha hb).comm h
    rw [G.pulledLink a h, G.pulledLink b h, G.overlap_app, G.overlap_app] at w
    apply (cancel_mono wj.hom).mp
    erw [Category.assoc, ← iterSquare_descent t p (G.obj m) q a b ha hb]
    exact ((Category.assoc _ _ _).symm.trans w.symm).trans (Category.assoc _ _ _).symm

/-- The transition between global representatives, descended in the finite stack at `n`. -/
def globalLink (hp : Sieve.ofArrows V p ∈ (Scheme.fppfTopology.over X) U)
    {n m : Exponent} (h : n.val ∣ m.val) :
    G.obj n ⟶ (component (K.transition n m h) U).obj (G.obj m) :=
  ((R n).stack.toPseudofunctor.fullyFaithfulToDescentData p hp).preimage (G.linkDatum h)

/-- Restricting a descended link gives the prescribed map on the cover. -/
lemma globalLink_spec (hp : Sieve.ofArrows V p ∈ (Scheme.fppfTopology.over X) U)
    {n m : Exponent} (h : n.val ∣ m.val) (i : ι) :
    (baseMap (R n).stack (p i).op.toLoc).map (G.globalLink hp h) = G.localLink i h :=
  congrArg (fun k ↦ k.hom i)
    (((R n).stack.toPseudofunctor.fullyFaithfulToDescentData p hp).map_preimage (G.linkDatum h))

end LevelGluing
end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
