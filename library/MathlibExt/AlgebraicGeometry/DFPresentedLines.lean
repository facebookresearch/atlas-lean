/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFPresentedLabels
public import MathlibExt.AlgebraicGeometry.DFFrameRealization

/-!
# Lines of inverse-image labels

Use all framed presentations as charts. The ratio on the common source neighborhood
descends to a change of frame on the test, hence determines a native line. The resulting
frame is compatible with every further test map.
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
  {b : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A basis for the inverse-image label `b` on the
test `p` consists of a framed source representative on the composite test and a proof that it
presents `b`. -/
structure Basis (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) (p : Y ⟶ V.left) where
  src : D.Framed ((p ≫ V.hom) ≫ f)
  valid : Presents f b p src.toRepresentative

namespace Basis

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Pull a basis presenting `b` on `p` back along
`a` to a basis for `b` on `q = a ≫ p`. -/
def pull (s : D.Basis f b p) (a : Z ⟶ Y) (e : a ≫ p = q) : D.Basis f b q :=
  ⟨s.src.pull a (by subst q; simp only [Category.assoc]), s.valid.pull a e⟩

private theorem pull_id (s : D.Basis f b p) : s.pull (𝟙 Y) (Category.id_comp p) = s := by
  exact Basis.mk.injEq _ _ _ _ |>.mpr s.src.pull_id

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For `a ≫ p = q` and `c ≫ q = r`, pulling a
basis back along `a` and then `c` agrees with pulling it back along `c ≫ a`. -/
theorem pull_pull (s : D.Basis f b p) (a : Z ⟶ Y) (e : a ≫ p = q)
    {r : R ⟶ V.left} (c : R ⟶ Z) (d : c ≫ q = r) :
    (s.pull a e).pull c d = s.pull (c ≫ a) (by rw [Category.assoc, e, d]) :=
  Basis.mk.injEq _ _ _ _ |>.mpr (s.src.pull_pull a c _ _)

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the change of frame function between two bases
for the same label on the same test, obtained by comparing their framed source representatives. -/
def ratio (s t : D.Basis f b p) : Γ(Y, ⊤) :=
  s.src.scalar t.src (s.valid.comparable t.valid)

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the change of frame function from a basis to
itself is one. -/
theorem ratio_self (s : D.Basis f b p) : s.ratio s = 1 :=
  Framed.scalar_eq _ (Framed.Ratio.refl s.src)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For three bases of the same label on one test,
the product of the two successive change of frame functions equals the direct change of frame
function. -/
theorem ratio_trans (s t u : D.Basis f b p) : s.ratio t * t.ratio u = s.ratio u :=
  Framed.scalar_trans _ _ _

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two bases of the same label on one test,
pulling back the change of frame function along a map of tests gives the change of frame
function between the pulled-back bases. -/
theorem ratio_pull (s t : D.Basis f b p) (a : Z ⟶ Y) (e : a ≫ p = q) :
    a.appTop (s.ratio t) = (s.pull a e).ratio (t.pull a e) :=
  Framed.scalar_pull _ a (by subst q; simp only [Category.assoc]) _

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A test over the chart of the inverse-image
label `b`, equipped with a basis presenting `b` on that test. -/
structure Chart (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) where
  space : Scheme.{u}
  map : space ⟶ V.left
  basis : D.Basis f b map

namespace Chart

variable {i j k : Chart D f b}

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the ratio of the two chart bases pulled back
along maps with equal composites to the target chart. -/
def change (a : Z ⟶ i.space) (d : Z ⟶ j.space) (e : a ≫ i.map = d ≫ j.map) : Γ(Z, ⊤) :=
  (i.basis.pull a rfl).ratio (j.basis.pull d e.symm)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. When both chart maps compose with the given
lifts to `q`, the transition function equals the ratio of the two bases transported to that
specified test `q`. -/
theorem change_eq (a : Z ⟶ i.space) (d : Z ⟶ j.space)
    (ha : a ≫ i.map = q) (hd : d ≫ j.map = q) :
    change a d (ha.trans hd.symm) = (i.basis.pull a ha).ratio (j.basis.pull d hd) := by
  subst q
  rfl

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the frame cocycle on the family of all tests
equipped with a basis for `b`, with transition functions given by ratios of the pulled-back
bases. -/
def cocycle (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) :
    Scheme.FrameCocycle (fun i : Chart D f b => i.map) where
  cover x := by
    obtain ⟨Y, p, hp, hx, H⟩ := D.local_presentation f b (𝟙 V.left) x
    rw [Category.comp_id] at H
    obtain ⟨s, h⟩ := H
    exact ⟨⟨Y, p, s, h⟩, hp, hx⟩
  coeff := change
  naturality {Z R i j} a d e l := by
    rw [change_eq a d rfl e.symm, ratio_pull _ _ l rfl, pull_pull, pull_pull]
    exact (change_eq _ _ _ _).symm
  diagonal a := ratio_self _
  trans {Z i j k} a d c h e := by
    rw [change_eq a d h rfl, change_eq d c rfl e.symm, change_eq a c h e.symm]
    exact ratio_trans _ _ _

end Chart

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A line bundle with local frames realizing the
cocycle of bases presenting the inverse-image label `b`. -/
def model (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) : (Chart.cocycle D f b).LineModel :=
  Classical.choice (Chart.cocycle D f b).nonempty_lineModel

end Basis

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Native line on the target chart associated to
an inverse-image label. -/
def inverseLine (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) : V.left.Modules :=
  (Basis.model D f b).line

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the module assigned to an inverse-image label by
the frame construction is a line bundle on its target chart. -/
theorem isLine_inverseLine (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) :
    CoherentCurveLinearSeries.IsLineBundle (D.inverseLine f b) := (Basis.model D f b).isLine

namespace Basis

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the test scheme and its map to the target chart,
equipped with the given basis for `b`. -/
def chart (s : D.Basis f b p) : Chart D f b := ⟨Y, p, s⟩

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the distinguished frame associated to a
presentation on a test. -/
def vec (s : D.Basis f b p) : TestSection (D.inverseLine f b) p :=
  (model D f b).chartFrame (i := s.chart) (𝟙 Y) (Category.id_comp p)

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the vector assigned to a basis frames the
pulled-back inverse-image line on the whole test scheme. -/
theorem frame (s : D.Basis f b p) : IsFrameOn s.vec ⊤ :=
  (model D f b).isFrame_chartFrame (i := s.chart) (𝟙 Y) (Category.id_comp p)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two bases `s` and `t` presenting the same
label on one test, the vector of `t` is the vector of `s` scaled by `s.ratio t`. -/
theorem vec_change (s t : D.Basis f b p) : t.vec = s.ratio t • s.vec := by
  have h := (model D f b).chartFrame_change (i := s.chart) (j := t.chart)
    (𝟙 Y) (𝟙 Y) (Category.id_comp p) (Category.id_comp p)
  have e := Chart.change_eq (i := s.chart) (j := t.chart) (𝟙 Y) (𝟙 Y)
    (Category.id_comp p) (Category.id_comp p)
  change Chart.change (i := s.chart) (j := t.chart) _ _ _ =
    (s.pull _ _).ratio (t.pull _ _) at e
  rw [pull_id, pull_id] at e
  exact h.trans (congrArg (· • s.vec) e)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If the source frames of two bases for the same
label have ratio `r`, the second target vector is `r` times the first. -/
theorem vec_ratio (s t : D.Basis f b p) {r : Γ(Y, ⊤)} (e : s.src.Ratio t.src r) :
    t.vec = r • s.vec :=
  (s.vec_change t).trans (congrArg (· • s.vec) (Framed.scalar_eq _ e))

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Restricting a basis vector along a map of
tests gives the vector of the pulled-back basis. -/
theorem vec_pull (s : D.Basis f b p) (a : Z ⟶ Y) (h : a ≫ p = q) :
    TestSection.res a h s.vec = (s.pull a h).vec := by
  subst q
  let t := s.pull a rfl
  have hc := (model D f b).chartFrame_comp (i := s.chart) (𝟙 Y) (Category.id_comp p) a
  refine hc.trans ?_
  have he := (model D f b).chartFrame_change (i := t.chart) (j := s.chart)
    (𝟙 Z) (a ≫ 𝟙 Y) (Category.id_comp (a ≫ p)) (by rw [Category.comp_id]; rfl)
  have d := Chart.change_eq (i := t.chart) (j := s.chart) (𝟙 Z) (a ≫ 𝟙 Y)
    (Category.id_comp (a ≫ p)) (by rw [Category.comp_id]; rfl)
  have k : s.pull (a ≫ 𝟙 Y) (by rw [Category.comp_id]) = t :=
    Basis.mk.injEq _ _ _ _ |>.mpr (Framed.pull_congr s.src (Category.comp_id a) _ _)
  change Chart.change (i := t.chart) (j := s.chart) _ _ _ =
    (t.pull _ _).ratio (s.pull _ _) at d
  rw [pull_id, k, ratio_self] at d
  exact he.trans ((congrArg (· • t.vec) d).trans (one_smul _ _))

end Basis
end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
