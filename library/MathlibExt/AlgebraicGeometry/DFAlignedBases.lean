/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFSimultaneousBases

/-!
# Aligning pairs of framed presentations

A pair of labels may be compared simultaneously after a further étale test. The two
comparison maps on the source can be chosen independently of the label in the pair.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
  {a b c : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}
  {P Q : Neighborhood ((p ≫ V.hom) ≫ f)}

omit [HasInverseImage f] in
private theorem align_labels {p : Y ⟶ X} {P Q : Neighborhood p}
    {a b : Label A P.1} {c d : Label A Q.1}
    (h : (Representative.mk P a).Related ⟨Q, c⟩)
    (k : (Representative.mk P b).Related ⟨Q, d⟩) :
    ∃ (R : Neighborhood p) (i : R ⟶ P) (j : R ⟶ Q),
      A.obj.map i.1.op a = A.obj.map j.1.op c ∧ A.obj.map i.1.op b = A.obj.map j.1.op d := by
  obtain ⟨U, m, n, hm⟩ := h
  obtain ⟨W, l, o, hl⟩ := k
  obtain ⟨R, u, w, he, hf⟩ := Neighborhood.common_pair m n l o
  refine ⟨R, u ≫ m, u ≫ n, ?_, ?_⟩
  · change A.obj.map (u.1 ≫ m.1).op a = A.obj.map (u.1 ≫ n.1).op c
    rw [mapComposition, mapComposition]
    exact congrArg (A.obj.map u.1.op) hm
  · rw [he, hf]
    change A.obj.map (w.1 ≫ l.1).op b = A.obj.map (w.1 ≫ o.1).op d
    rw [mapComposition, mapComposition]
    exact congrArg (A.obj.map w.1.op) hl

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Source labels on the same neighborhood
presenting `a` and `b` have product presenting `a * b` on that test. -/
theorem presents_mul {x y : Label A P.1}
    (h : Presents f a p ⟨P, x⟩) (k : Presents f b p ⟨P, y⟩) :
    Presents f (a * b) p ⟨P, x * y⟩ := by
  obtain ⟨R, i, j, e, d⟩ := align_labels (P := Neighborhood.change f _ P)
    (Q := (atTest a p).chart) (a := generator f A _ x) (b := generator f A _ y)
    (c := a) (d := b) h k
  refine ⟨R, i, j, ?_⟩
  let B := (monoidPullback f).obj A
  change B.obj.map i.1.op (generator f A P.1 (x * y)) = B.obj.map j.1.op (a * b)
  rw [map_mul, map_mul, map_mul, e, d]

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the unit label on any source neighborhood of the
composite test presents the unit inverse-image label. -/
theorem presents_one (P : Neighborhood ((p ≫ V.hom) ≫ f)) :
    Presents (A := A) f (1 : Label ((monoidPullback f).obj A) V) p ⟨P, 1⟩ := by
  obtain ⟨R, ⟨i⟩, ⟨j⟩⟩ := common_neighborhood (Neighborhood.change f _ P)
    (atTest (1 : Label ((monoidPullback f).obj A) V) p).chart
  refine ⟨R, i, j, ?_⟩
  let B := (monoidPullback f).obj A
  change B.obj.map i.1.op (generator f A P.1 1) = B.obj.map j.1.op 1
  rw [map_one, map_one, map_one]

namespace BasisAt

private theorem related_locally (s : D.BasisAt f a p P) (t : D.BasisAt f a p Q) (y : Y) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), Etale i ∧ y ∈ Set.range i ∧
      ∀ (q : Z ⟶ V.left) (e : i ≫ p = q),
        (s.pull i e).basis.src.toRepresentative.Related
          (t.pull i e).basis.src.toRepresentative := by
  obtain ⟨Z, i, hi, hy, h⟩ := Representative.local_related f (p ≫ V.hom)
    (b := s.basis.src.toRepresentative) (c := t.basis.src.toRepresentative) (by
      have h := s.valid
      have k := t.valid
      unfold Presents Above at h k
      exact h.trans k.symm) y
  refine ⟨Z, i, hi, hy, ?_⟩
  intro q e
  have aux {r : Y ⟶ X} {x y : Representative A r} (h : (x.pull i rfl).Related (y.pull i rfl))
      {d : Z ⟶ X} (k : i ≫ r = d) : (x.pull i k).Related (y.pull i k) := by subst d; exact h
  exact aux h (by rw [← e]; simp)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given two pairs of bases for the same two
labels, each pair on a common source neighborhood, étale locally at any test point there is a
single refinement of both neighborhoods on which the two pairs of source labels agree
componentwise. -/
theorem align (s : D.BasisAt f a p P) (t : D.BasisAt f b p P)
    (s' : D.BasisAt f a p Q) (t' : D.BasisAt f b p Q) (y : Y) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), Etale i ∧ y ∈ Set.range i ∧
      ∃ (R : Neighborhood (((i ≫ p) ≫ V.hom) ≫ f))
        (j : R ⟶ (s.pull i rfl).basis.src.chart) (l : R ⟶ (s'.pull i rfl).basis.src.chart),
        ((s.pull i rfl).restrict j).label = ((s'.pull i rfl).restrict l).label ∧
        ((t.pull i rfl).restrict j).label = ((t'.pull i rfl).restrict l).label := by
  obtain ⟨W, a, ha, ⟨w, hw⟩, h⟩ := s.related_locally s' y
  obtain ⟨Z, b, hb, ⟨z, hz⟩, k⟩ := (t.pull a rfl).related_locally (t'.pull a rfl) w
  have e := (Category.assoc b a p).symm
  have hs := (h _ rfl).pull b (show b ≫ ((a ≫ p) ≫ V.hom) ≫ f =
    (((b ≫ a) ≫ p) ≫ V.hom) ≫ f by simp)
  have ht := k _ e
  have ea : a ≫ (p ≫ V.hom) ≫ f = ((a ≫ p) ≫ V.hom) ≫ f := by simp
  have eb : b ≫ ((a ≫ p) ≫ V.hom) ≫ f = (((b ≫ a) ≫ p) ≫ V.hom) ≫ f := by simp
  change ((t.basis.src.toRepresentative.pull a ea).pull b eb).Related
    ((t'.basis.src.toRepresentative.pull a ea).pull b eb) at ht
  change ((s.basis.src.toRepresentative.pull a ea).pull b eb).Related
    ((s'.basis.src.toRepresentative.pull a ea).pull b eb) at hs
  rw [rep_pull_pull, rep_pull_pull] at hs ht
  exact ⟨Z, b ≫ a, inferInstance, ⟨z, by rw [Scheme.Hom.comp_apply, hz, hw]⟩,
    align_labels hs ht⟩

end BasisAt
end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
