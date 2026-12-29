/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFEtaleTestRefinements
public import MathlibExt.AlgebraicGeometry.DFFrameCoordinates

/-!
# Base change of labels on tests

The generator map respects comparison on a common neighborhood. Conversely, equality
of its images gives a common source neighborhood étale locally on the test scheme.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} (f : T ⟶ X) (q : Y ⟶ T)

namespace Neighborhood

/-- A chart morphism carrying the chosen lift of `q` to the lift in the target chart defines a
morphism of neighborhoods of `q`. -/
def arrow {P Q : Neighborhood q} (i : P.1 ⟶ Q.1) (h : base P ≫ i.left = base Q) : P ⟶ Q :=
  ⟨i, Over.OverMorphism.ext h⟩

/-- Lift a test to the base change of its chosen neighborhood. -/
def change (P : Neighborhood (q ≫ f)) : Neighborhood q :=
  ofMap (U := (etaleBaseChange f).obj P.1) (pullback.lift (base P) q (over P))
    (pullback.lift_snd _ _ _)

/-- Projecting a base-changed lift recovers the given lift by `pullback.lift_fst`. -/
theorem change_projection (P : Neighborhood (q ≫ f)) :
    base (change f q P) ≫ projection f P.1 = base P := pullback.lift_fst _ _ _

/-- A chart map over `T` to the base change of `Q` defines an arrow to the base-changed
neighborhood if its composite with the source lift and the projection is the lift of `Q`. -/
def toChange {P : Neighborhood q} {Q : Neighborhood (q ≫ f)}
    (i : P.1 ⟶ (etaleBaseChange f).obj Q.1)
    (h : base P ≫ i.left ≫ projection f Q.1 = base Q) : P ⟶ change f q Q :=
  arrow q i (by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (h.trans (change_projection f q Q).symm)
    · change (base P ≫ i.left) ≫ ((etaleBaseChange f).obj Q.1).hom =
        base (change f q Q) ≫ (change f q Q).1.hom
      rw [Category.assoc, Over.w, over, over])

private def changeMap {P Q : Neighborhood (q ≫ f)} (i : P ⟶ Q) :
    change f q P ⟶ change f q Q :=
  toChange f q ((etaleBaseChange f).map i.1) (by
    rw [SmallEtaleGeometry.projection_naturality, ← Category.assoc, change_projection, fac])

private theorem change_pull (a : Z ⟶ Y) (P : Neighborhood (q ≫ f)) :
    (pull a rfl).obj (change f q P) =
      change f (a ≫ q) ((pull a (Category.assoc a q f).symm).obj P) := by
  have h : a ≫ base (change f q P) =
      base (change f (a ≫ q) ((pull a (Category.assoc a q f).symm).obj P)) := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (change_projection f q P)).trans
        (change_projection f (a ≫ q) ((pull a (Category.assoc a q f).symm).obj P)).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (over (change f q P))).trans
        (over (change f (a ≫ q) ((pull a (Category.assoc a q f).symm).obj P))).symm)
  exact congrArg ((lifts (a ≫ q)).elementsMk ((etaleBaseChange f).obj P.1))
    (Over.OverMorphism.ext h)

end Neighborhood

variable [HasInverseImage f] {A : MonoidSheaf X}

namespace Representative

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Send a representative over `q ≫ f` to the
representative over `q` given by its base-changed neighborhood and the generator of its label. -/
def image (b : Representative A (q ≫ f)) :
    Representative ((monoidPullback f).obj A) q :=
  ⟨Neighborhood.change f q b.chart, generator f A _ b.label⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Related representatives over `q ≫ f` have
related images over `q` under the inverse-image generator map. -/
theorem Related.image {b c : Representative A (q ≫ f)} (h : b.Related c) :
    (b.image f q).Related (c.image f q) := by
  obtain ⟨D, i, j, e⟩ := h
  refine ⟨_, Neighborhood.changeMap f q i, Neighborhood.changeMap f q j, ?_⟩
  change ((monoidPullback f).obj A).obj.map ((etaleBaseChange f).map i.1).op
      (generator f A _ b.label) =
    ((monoidPullback f).obj A).obj.map ((etaleBaseChange f).map j.1).op (generator f A _ c.label)
  rw [DeligneFaltingsInverseImages.generator_naturality,
    DeligneFaltingsInverseImages.generator_naturality, e]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Forming the inverse-image representative over
`q` commutes with precomposition of the test by `a`. -/
theorem image_pull (a : Z ⟶ Y) (b : Representative A (q ≫ f)) :
    (b.image f q).pull a rfl = (b.pull a (Category.assoc a q f).symm).image f (a ≫ q) := by
  have h := Neighborhood.change_pull f q a b.chart
  exact Representative.mk.injEq _ _ _ _ |>.mpr ⟨h, heq_of_eq rfl⟩

open Neighborhood

omit [HasInverseImage f] in
private theorem lift_over {P : Neighborhood q} {W : T.Etale} {U : X.Etale}
    (l : W ⟶ P.1) (k : W ⟶ (etaleBaseChange f).obj U)
    {a : Z ⟶ Y} {w : Z ⟶ W.left} (hw : a ≫ base P = w ≫ l.left) :
    (w ≫ k.left ≫ projection f U) ≫ U.hom = a ≫ q ≫ f := by
  have e : projection f U ≫ U.hom = ((etaleBaseChange f).obj U).hom ≫ f :=
    pullback.condition
  rw [Category.assoc, Category.assoc, e, ← Category.assoc k.left,
    show k.left ≫ ((etaleBaseChange f).obj U).hom = W.hom from Over.w k.hom,
    ← Category.assoc, ← show l.left ≫ P.1.hom = W.hom from Over.w l.hom, ← Category.assoc,
    ← hw, Category.assoc, Category.assoc, ← Category.assoc (base P), over]

omit [HasInverseImage f] in
private theorem lift_fac {P : Neighborhood q} {W : T.Etale} {D : X.Etale}
    (l : W ⟶ P.1) (k : W ⟶ (etaleBaseChange f).obj D)
    {a : Z ⟶ Y} {w : Z ⟶ W.left} (hw : a ≫ base P = w ≫ l.left)
    {Q : Neighborhood (q ≫ f)} (i : P ⟶ change f q Q) (r : D ⟶ Q.1)
    (e : l ≫ i.1 = k ≫ (etaleBaseChange f).map r) :
    (w ≫ k.left ≫ projection f D) ≫ r.left = a ≫ base Q := by
  have h : l.left ≫ i.1.left = k.left ≫ ((etaleBaseChange f).map r).left :=
    congrArg (fun z => z.left) e
  rw [Category.assoc, Category.assoc, ← SmallEtaleGeometry.projection_naturality,
    ← Category.assoc k.left, ← h, ← Category.assoc w, ← Category.assoc, ← hw,
    Category.assoc, Category.assoc, ← Category.assoc (base P), fac, change_projection]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If the images over `q` of two source
representatives agree after common refinement, then each point of the test has an étale
neighborhood on which the pulled-back source representatives agree after common refinement. -/
theorem local_related {b c : Representative A (q ≫ f)}
    (e : (b.image f q).Related (c.image f q)) (y : Y) :
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      (b.pull a rfl).Related (c.pull a rfl) := by
  obtain ⟨P, i, j, h⟩ := e
  let x := ((monoidPullback f).obj A).obj.map i.1.op (generator f A b.chart.1 b.label)
  let B : Presentation f A P.1 x := ⟨b.chart.1, b.label, i.1, rfl⟩
  let C : Presentation f A P.1 x := ⟨c.chart.1, c.label, j.1, h.symm⟩
  obtain ⟨W, l, hl, D, r, t, k, he, hr, ht⟩ := B.common C (base P y)
  obtain ⟨Z, a, ha, hy, w, hw⟩ := l.left.etale_lift (base P) y hl
  let R := ofMap (U := D) _ (lift_over f q l k hw)
  exact ⟨Z, a, ha, hy, R, arrow _ r (lift_fac f q l k hw i r hr),
    arrow _ t (lift_fac f q l k hw j t ht), he⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given a representative of the inverse-image
monoid sheaf over `q`, every point of the test has an étale neighborhood on which the
pulled-back representative agrees after common refinement with the image of a source
representative. -/
theorem local_source (b : Representative ((monoidPullback f).obj A) q) (y : Y) :
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∃ s : Representative A ((a ≫ q) ≫ f), (s.image f _).Related (b.pull a rfl) := by
  obtain ⟨W, l, hl, ⟨P⟩⟩ := Presentation.cover f A b.label (base b.chart y)
  obtain ⟨Z, a, ha, hy, w, hw⟩ := l.left.etale_lift (base b.chart) y hl
  let R := ofMap (U := W) w (show w ≫ W.hom = a ≫ q by
    rw [← show l.left ≫ b.chart.1.hom = W.hom from Over.w l.hom, ← Category.assoc,
      ← hw, Category.assoc, over])
  let Q := ofMap (U := P.source) _ ((lift_over f q l P.lift hw).trans (Category.assoc a q f).symm)
  exact ⟨Z, a, ha, hy, ⟨Q, P.label⟩, R, toChange _ _ P.lift rfl,
    arrow _ l hw.symm, P.eq⟩

end Representative
end MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
