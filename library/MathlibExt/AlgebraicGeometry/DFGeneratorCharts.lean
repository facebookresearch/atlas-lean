/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFPointedRefinements
public import MathlibExt.AlgebraicGeometry.DeligneFaltingsInverseImages

/-!
# Charts presenting inverse-image labels

Every label is given étale locally by a section from the source. Two such presentations
of the same label agree after refining both the source and the target.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

variable {X T : Scheme.{u}} (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)

/-- Sections of the monoid sheaf `A` on the étale chart `U`. -/
abbrev Label {X : Scheme.{u}} (A : MonoidSheaf X) (U : X.Etale) := A.obj.obj (op U)

variable {V W : T.Etale}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A presentation of a label `b` of the
inverse-image monoid sheaf on `V` consists of a source chart and label and a map from `V` to the
base-changed chart along which the generator restricts to `b`. -/
structure Presentation (V : T.Etale) (b : Label ((monoidPullback f).obj A) V) where
  source : X.Etale
  label : Label A source
  lift : V ⟶ (etaleBaseChange f).obj source
  eq : ((monoidPullback f).obj A).obj.map lift.op (generator f A source label) = b

open Scheme (pointSmallEtale)

private theorem neighborhood (P : ∀ {W : T.Etale}, (W ⟶ V) → Prop)
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ T)
      (v : (pointSmallEtale s).fiber.obj V),
      ∃ (W : T.Etale) (i : W ⟶ V) (w : (pointSmallEtale s).fiber.obj W),
        (pointSmallEtale s).fiber.map i w = v ∧ P i)
    (x : V.left) : ∃ (W : T.Etale) (i : W ⟶ V), x ∈ Set.range i.left ∧ P i := by
  let K := SeparableClosure (V.left.residueField x)
  let v : Spec (.of K) ⟶ V.left := Spec.map (CommRingCat.ofHom
    (algebraMap (V.left.residueField x) K)) ≫ V.left.fromSpecResidueField x
  obtain ⟨W, i, w, e, hi⟩ := h (v ≫ V.hom) (Over.homMk v rfl)
  have he : w.left ≫ i.left = v := congrArg Over.Hom.left e
  refine ⟨W, i, ⟨w.left (default : Spec (.of K)), ?_⟩, hi⟩
  exact (congrArg (fun a : Spec (.of K) ⟶ V.left => a default) he).trans
    (V.left.fromSpecResidueField_apply x _)

namespace Presentation

variable (b : Label ((monoidPullback f).obj A) V)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a label `b` of the inverse-image monoid
sheaf on `V` and each point of `V`, there is an étale refinement of `V` through the point on
which the restriction of `b` admits a presentation. -/
theorem cover (x : V.left) :
    ∃ (W : T.Etale) (i : W ⟶ V), x ∈ Set.range i.left ∧
      Nonempty (Presentation f A W (((monoidPullback f).obj A).obj.map i.op b)) := by
  refine neighborhood (V := V) (fun {W} i =>
    Nonempty (Presentation f A W (((monoidPullback f).obj A).obj.map i.op b))) ?_ x
  intro Ω _ _ s v
  obtain ⟨U, y, W, i, j, w, hi, e⟩ := pointed_generator s f A v b
  exact ⟨W, i, w, hi, ⟨⟨U, y, j, e.symm⟩⟩⟩

variable {f A b}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given two presentations of the same
inverse-image label on `V`, each point of `V` lies under an étale refinement on which both lifts
factor through a single map to the base change of a common source refinement. The two source
labels restrict to the same label there. -/
theorem common (P Q : Presentation f A V b) (x : V.left) :
    ∃ (W : T.Etale) (i : W ⟶ V), x ∈ Set.range i.left ∧
      ∃ (D : X.Etale) (r : D ⟶ P.source) (t : D ⟶ Q.source)
        (j : W ⟶ (etaleBaseChange f).obj D),
        A.obj.map r.op P.label = A.obj.map t.op Q.label ∧
        i ≫ P.lift = j ≫ (etaleBaseChange f).map r ∧
        i ≫ Q.lift = j ≫ (etaleBaseChange f).map t := by
  refine neighborhood (V := V) (fun {W} i =>
    ∃ (D : X.Etale) (r : D ⟶ P.source) (t : D ⟶ Q.source)
      (j : W ⟶ (etaleBaseChange f).obj D),
      A.obj.map r.op P.label = A.obj.map t.op Q.label ∧
      i ≫ P.lift = j ≫ (etaleBaseChange f).map r ∧
      i ≫ Q.lift = j ≫ (etaleBaseChange f).map t) ?_ x
  intro Ω _ _ s v
  obtain ⟨D, r, t, h, W, i, j, w, hi, hr, ht⟩ :=
    pointed_common s f A v P.lift Q.lift P.label Q.label (P.eq.trans Q.eq.symm)
  exact ⟨W, i, w, hi, D, r, t, j, h, hr, ht⟩

end Presentation
end MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
