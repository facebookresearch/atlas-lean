/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFFrameRatios

/-!
# Framed presentations of inverse-image labels

A section on a target chart can be tested at any map into that chart. A source label
presents it on the test if the image label agrees on some common target neighborhood.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z R : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}

open Neighborhood

variable {U : X.Etale} {p : Y ⟶ T} {q : Z ⟶ T}

omit [HasInverseImage f] in
/-- For `a ≫ p = q` and `b ≫ q = r`, pulling a representative back along `a` and then `b` equals
pulling it back along `b ≫ a`. -/
theorem rep_pull_pull {S : Scheme.{u}} {A : MonoidSheaf S} {p : Y ⟶ S} {q : Z ⟶ S}
    {r : R ⟶ S} (t : Representative A p) (a : Z ⟶ Y) (b : R ⟶ Z)
    (e : a ≫ p = q) (h : b ≫ q = r) :
    (t.pull a e).pull b h = t.pull (b ≫ a) (by rw [Category.assoc, e, h]) := by
  let pack := fun i : (lifts r).obj t.chart.1 =>
    Representative.mk (A := A) ((lifts r).elementsMk t.chart.1 i) t.label
  exact congrArg pack (show ((t.pull a e).pull b h).chart.2 =
    (t.pull (b ≫ a) (by rw [Category.assoc, e, h])).chart.2 from
    Over.OverMorphism.ext (Category.assoc b a t.chart.base).symm)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A representative of the source sheaf over
`p ≫ f` lies above a representative of the inverse image over `p` if its image agrees with the
latter after common refinement. -/
def Above (f : T ⟶ X) [HasInverseImage f] (p : Y ⟶ T)
    (b : Representative ((monoidPullback f).obj A) p) (s : Representative A (p ≫ f)) :=
  (s.image f p).Related b

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If the image of a source representative is
related to a target representative, this remains true after pulling both back along the same map
of tests. -/
theorem Above.pull {b : Representative ((monoidPullback f).obj A) p}
    {s : Representative A (p ≫ f)} (h : Above f p b s) (a : Z ⟶ Y) (e : a ≫ p = q) :
    Above f q (b.pull a e) (s.pull a (by rw [← e, Category.assoc])) := by
  subst q
  unfold Above at *
  rw [← Representative.image_pull]
  exact h.pull _ _

omit [HasInverseImage f] in
private theorem rebase_frame {p q : Y ⟶ X} {r : Z ⟶ X} {b : Representative A r}
    {a : Y ⟶ Z} (s : D.Framed p) (e : a ≫ r = p) (k : a ≫ r = q)
    (h : s.toRepresentative.Related (b.pull a e)) :
    ∃ t : D.Framed q, t.toRepresentative.Related (b.pull a k) := by
  subst p q
  exact ⟨s, h⟩

/-- Local existence with the prescribed parenthesization of the composite test. -/
private theorem above_frame (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Representative ((monoidPullback f).obj A) p) (y : Y) :
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∀ q : Z ⟶ T, ∀ e : a ≫ p = q,
        ∃ s : D.Framed (q ≫ f), Above f q (b.pull a e) s.toRepresentative := by
  obtain ⟨Z, a, ha, ⟨z, hz⟩, s, hs⟩ := b.local_source f p y
  obtain ⟨R, i, hi, ⟨w, hw⟩, t, ht⟩ := D.local_frame s z
  refine ⟨R, i ≫ a, inferInstance, ⟨w, by rw [Scheme.Hom.comp_apply, hw, hz]⟩, ?_⟩
  intro q e
  have k : i ≫ a ≫ p = q := (Category.assoc i a p).symm.trans e
  have d : i ≫ (a ≫ p) ≫ f = q ≫ f := (Category.assoc i _ _).symm.trans (congrArg (· ≫ f) k)
  have hh := Above.pull (show Above f (a ≫ p) (b.pull a rfl) s from hs) i k
  rw [rep_pull_pull] at hh
  obtain ⟨u, hu⟩ := rebase_frame t rfl d ht
  exact ⟨u, (hu.image f q).trans hh⟩

variable {b : Label ((monoidPullback f).obj A) V}

/-- The target label as a representative at a test map into its étale chart. -/
def atTest {B : MonoidSheaf T} (b : Label B V) (p : Y ⟶ V.left) :
    Representative B (p ≫ V.hom) := ⟨ofMap (U := V) p rfl, b⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A source representative presents the
inverse-image label `b` on a test over its chart if the image of the representative agrees after
common refinement with the representative of `b` on the test. -/
def Presents (f : T ⟶ X) [HasInverseImage f] (b : Label ((monoidPullback f).obj A) V)
    (p : Y ⟶ V.left) (s : Representative A ((p ≫ V.hom) ≫ f)) :=
  Above f _ (atTest b p) s

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. At every point of a test over `V`, an
inverse-image label on `V` admits a framed source presentation after passing to an étale
neighborhood of the point. -/
theorem local_presentation (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) (p : Y ⟶ V.left) (y : Y) :
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∃ s : D.Framed (((a ≫ p) ≫ V.hom) ≫ f), Presents f b (a ≫ p) s.toRepresentative := by
  obtain ⟨Z, a, ha, hy, h⟩ := D.above_frame f (atTest b p) y
  exact ⟨Z, a, ha, hy, h _ (Category.assoc a p V.hom).symm⟩

namespace Presents

variable {p : Y ⟶ V.left} {q : Z ⟶ V.left}
  {s t : Representative A ((p ≫ V.hom) ≫ f)}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A source representative presenting an
inverse-image label on a test still presents it after pullback along any map to that test. -/
theorem pull (h : Presents f b p s) (a : Z ⟶ Y) (e : a ≫ p = q) :
    Presents f b q (s.pull a (by subst q; simp only [Category.assoc])) := by
  subst q
  exact Above.pull h a (Category.assoc a p V.hom).symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A representative related to one presenting an
inverse-image label on a test presents the same label there. -/
theorem of_related (h : Presents f b p s) (e : t.Related s) :
    Presents f b p t := (e.image f _).trans h

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Two framed source representatives presenting
the same inverse-image label on a test are comparable étale locally on that test. -/
theorem comparable {s t : D.Framed ((p ≫ V.hom) ≫ f)}
    (h : Presents f b p s.toRepresentative) (k : Presents f b p t.toRepresentative) :
    s.Comparable t := by
  apply Framed.comparable_of_image f (p ≫ V.hom)
  unfold Presents Above at h k
  exact h.trans k.symm

end Presents
end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
