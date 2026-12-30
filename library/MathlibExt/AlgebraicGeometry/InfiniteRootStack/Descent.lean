/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Pullback

/-!
# Descent of the components of a compatible family

For an fppf cover in the slice over `X`, the functor from compatible families to descent data
is fully faithful: a compatible family of local morphisms glues to exactly one global morphism.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GeneralStackGeometry DenominatorRootStacks DeligneFaltingsSheaves FiniteRootTowers
open EtaleMonoidInverseImage Pseudofunctor

universe t u
variable {X : Scheme.{u}} [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} (K : GlobalTower I D R) {ι : Type t} {U : Over X} {V : ι → Over X}
  {p : ∀ i, V i ⟶ U}

/-- Read a descent datum in the `n`th finite stack. -/
def levelDatum (P : (familyPseudo K).DescentData p) (n : Exponent) :
    (R n).stack.toPseudofunctor.DescentData p where
  obj i := (P.obj i).obj n
  hom _ q _ _ a b ha hb := (P.hom q a b ha hb).app n
  pullHom_hom _ _ g q q' hq _ _ a b ha hb a' b' ha' hb' :=
    congrArg (fun l ↦ l.app n) (P.pullHom_hom g q q' hq a b ha hb a' b' ha' hb')
  hom_self _ q _ a ha := congrArg (fun l ↦ l.app n) (P.hom_self q a ha)
  hom_comp _ q _ _ _ a b c ha hb hc := congrArg (fun l ↦ l.app n) (P.hom_comp q a b c ha hb hc)

/-- Read a morphism of descent data at one level of the tower. -/
def levelArrow {P Q : (familyPseudo K).DescentData p} (l : P ⟶ Q) (n : Exponent) :
    levelDatum K P n ⟶ levelDatum K Q n where
  hom i := (l.hom i).app n
  comm _ q _ _ a b ha hb := congrArg (fun k ↦ k.app n) (l.comm q a b ha hb)

variable (hp : Sieve.ofArrows V p ∈ (Scheme.fppfTopology.over X) U)

include hp in
/-- A map of objects at one level is determined on a covering family. -/
lemma level_ext (n : Exponent) {x y : (R n).stack.Fibre U} {a b : x ⟶ y}
    (w : ∀ i, (baseMap (R n).stack (p i).op.toLoc).map a =
      (baseMap (R n).stack (p i).op.toLoc).map b) : a = b :=
  ((R n).stack.toPseudofunctor.fullyFaithfulToDescentData p hp).map_injective
    (DescentData.hom_ext w)

/-- Glue a morphism between restrictions of two global families at one finite level. -/
def gluedArrow {P Q : (stackDiagram K U).Family}
    (l : ((familyPseudo K).toDescentData p).obj P ⟶ ((familyPseudo K).toDescentData p).obj Q)
    (n : Exponent) : P.obj n ⟶ Q.obj n :=
  ((R n).stack.toPseudofunctor.fullyFaithfulToDescentData p hp).preimage (levelArrow K l n)

/-- The glued arrow restricts to the prescribed component on each member of the cover. -/
lemma gluedArrow_spec {P Q : (stackDiagram K U).Family}
    (l : ((familyPseudo K).toDescentData p).obj P ⟶ ((familyPseudo K).toDescentData p).obj Q)
    (n : Exponent) (i : ι) :
    (baseMap (R n).stack (p i).op.toLoc).map (gluedArrow K hp l n) = (l.hom i).app n :=
  congrArg (fun a ↦ a.hom i)
    (((R n).stack.toPseudofunctor.fullyFaithfulToDescentData p hp).map_preimage (levelArrow K l n))

/-- Morphisms of compatible families glue uniquely, since their defining squares may be
checked after a cover. -/
def familyDescentFullyFaithful : ((familyPseudo K).toDescentData p).FullyFaithful where
  preimage {P Q} l := ⟨gluedArrow K hp l, fun {n m} h ↦ by
    apply level_ext (R := R) hp n
    intro i
    let L := baseChange K (p i).op.toLoc
    apply (cancel_mono ((L.square h).hom.app (Q.obj m))).mp
    have nat := (L.square h).hom.naturality (gluedArrow K hp l m)
    dsimp only [Functor.comp_map] at nat
    change (L.app n).map _ ≫ _ = (L.app n).map _ ≫ _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, nat]
    erw [gluedArrow_spec K hp l n i, gluedArrow_spec K hp l m i]
    exact ((l.hom i).comm h).trans (Category.assoc _ _ _)⟩
  map_preimage l := DescentData.hom_ext fun i ↦ FamilyDiagram.Arrow.ext
    (funext fun n ↦ gluedArrow_spec K hp l n i)
  preimage_map f := FamilyDiagram.Arrow.ext (funext fun n ↦ level_ext (R := R) hp n
    (fun i ↦ gluedArrow_spec K hp _ n i))

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
