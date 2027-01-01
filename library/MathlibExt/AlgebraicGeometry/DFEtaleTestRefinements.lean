/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFGeneratorCharts
import Mathlib.CategoryTheory.Functor.TypeValuedFlat

/-!
# Étale neighborhoods of arbitrary test maps

Use the category of elements of the functor of lifts. Its cofilteredness lets two
comparisons of labels be tested on a single refinement, with equal composite maps.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

variable {X Y Z : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ X}

/-- Lifts of a fixed test map through an étale chart. -/
abbrev lifts (p : Y ⟶ X) : X.Etale ⥤ Type u :=
  Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk p))

/-- An étale neighborhood equipped with a lift of the whole test scheme. -/
abbrev Neighborhood (p : Y ⟶ X) := (lifts p).Elements

namespace Neighborhood

private local instance cofiltered : IsCofiltered (Neighborhood p) :=
  Functor.isCofiltered_elements _

/-- A lift of `p` through an étale chart defines a neighborhood of `p`. -/
def ofMap {U : X.Etale} (a : Y ⟶ U.left) (h : a ≫ U.hom = p) : Neighborhood p :=
  (lifts p).elementsMk U (Over.homMk a h)

/-- The lift of the test map to the étale chart of a neighborhood. -/
abbrev base (P : Neighborhood p) : Y ⟶ P.1.left := P.2.left

/-- The lift is over the given test map by `Over.w`. -/
theorem over (P : Neighborhood p) : base P ≫ P.1.hom = p := Over.w P.2

/-- Composing the lift in the source neighborhood with a morphism of neighborhoods gives the
lift in its target. -/
theorem fac {P Q : Neighborhood p} (i : P ⟶ Q) : base P ≫ i.1.left = base Q :=
  congrArg Over.Hom.left i.2

/-- Change the test scheme without changing its chosen étale chart. -/
def pull (a : Z ⟶ Y) (h : a ≫ p = q) : Neighborhood p ⥤ Neighborhood q where
  obj P := ofMap (U := P.1) (a ≫ base P) (by rw [Category.assoc, over, h])
  map {P Q} i := ⟨i.1, by
    apply Over.OverMorphism.ext
    change (a ≫ base P) ≫ i.1.left = a ≫ base Q
    rw [Category.assoc, fac]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Apply `IsCofiltered.bowtie` to the category of lifts of a test map to equalize
two pairs of chart maps simultaneously on a refinement. -/
theorem common_pair {A B P Q : Neighborhood p} (a : P ⟶ A) (b : P ⟶ B)
    (c : Q ⟶ A) (d : Q ⟶ B) :
    ∃ (R : Neighborhood p) (i : R ⟶ P) (j : R ⟶ Q), i ≫ a = j ≫ c ∧ i ≫ b = j ≫ d :=
  IsCofiltered.bowtie a c b d

end Neighborhood

/-- A source label represented on an étale neighborhood of a test map. -/
structure Representative (A : MonoidSheaf X) (p : Y ⟶ X) where
  chart : Neighborhood p
  label : Label A chart.1

namespace Representative

variable {A : MonoidSheaf X}

/-- Two labels coincide after restriction to a common étale neighborhood. -/
def Related (b c : Representative A p) : Prop :=
  ∃ (P : Neighborhood p) (i : P ⟶ b.chart) (j : P ⟶ c.chart),
    A.obj.map i.1.op b.label = A.obj.map j.1.op c.label

variable {b c d : Representative A p}

/-- The common refinement witnessing that two representatives are related also relates them in
reverse order. -/
theorem Related.symm (e : b.Related c) : c.Related b := by
  obtain ⟨P, i, j, h⟩ := e
  exact ⟨P, j, i, h.symm⟩

/-- If two successive pairs of representatives agree after refinement, the first and last
representatives agree after refinement. -/
theorem Related.trans (e : b.Related c) (e' : c.Related d) : b.Related d := by
  obtain ⟨P, i, j, h⟩ := e
  obtain ⟨Q, k, l, h'⟩ := e'
  obtain ⟨R, r, t, hr, _⟩ := Neighborhood.common_pair j j k k
  refine ⟨R, r ≫ i, t ≫ l, ?_⟩
  have eq : r.1 ≫ j.1 = t.1 ≫ k.1 := congrArg (fun u => u.1) hr
  change A.obj.map (r.1 ≫ i.1).op b.label = A.obj.map (t.1 ≫ l.1).op d.label
  rw [DeligneFaltingsSheaves.mapComposition, DeligneFaltingsSheaves.mapComposition,
    h, ← h', ← DeligneFaltingsSheaves.mapComposition, eq, DeligneFaltingsSheaves.mapComposition]

/-- Pull a representative of `p` back to `q = a ≫ p` by precomposing its lift with `a` and
retaining its label. -/
def pull (a : Z ⟶ Y) (h : a ≫ p = q) (b : Representative A p) : Representative A q :=
  ⟨(Neighborhood.pull a h).obj b.chart, b.label⟩

/-- Representatives related over `p` remain related after precomposition by any `a` with `a ≫ p
= q`. -/
theorem Related.pull (e : b.Related c) (a : Z ⟶ Y) (h : a ≫ p = q) :
    (b.pull a h).Related (c.pull a h) := by
  obtain ⟨P, i, j, w⟩ := e
  exact ⟨_, (Neighborhood.pull a h).map i, (Neighborhood.pull a h).map j, w⟩

end Representative
end MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
