/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFReindexLaws
import Mathlib.CategoryTheory.Functor.TypeValuedFlat

/-!
# Simultaneous presentations of labels

A fixed neighborhood can support more than one framed label. Refine the neighborhood
and restrict each source section to present several labels at once, with the same
canonical frame on the test scheme.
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

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A source label presenting `b` at the test `p`
on the specified neighborhood `P`, together with a global frame of its line on the source chart. -/
structure BasisAt (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) (p : Y ⟶ V.left)
    (P : Neighborhood ((p ≫ V.hom) ≫ f)) where
  label : Label A P.1
  vec : D.Sections label
  frame : IsFrameOn vec ⊤
  valid : Presents f b p ⟨P, label⟩

namespace BasisAt

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Regard a basis on a specified source
neighborhood as a basis of the same label on the test, forgetting the choice of neighborhood as
an index. -/
def basis (s : D.BasisAt f b p P) : D.Basis f b p :=
  ⟨⟨⟨P, s.label⟩, s.vec, s.frame⟩, s.valid⟩

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the test vector of the inverse-image line
obtained from a basis on the specified source neighborhood. -/
def target (s : D.BasisAt f b p P) : TestSection (D.inverseLine f b) p := s.basis.vec

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the target vector of a basis on a specified
source neighborhood frames the inverse-image line on the entire test. -/
theorem target_frame (s : D.BasisAt f b p P) : IsFrameOn s.target ⊤ := s.basis.frame

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Restrict a basis along a morphism of source
neighborhoods by restricting its source label and moving its frame. -/
def restrict (s : D.BasisAt f b p P) (i : Q ⟶ P) : D.BasisAt f b p Q where
  label := A.obj.map i.1.op s.label
  vec := D.move i.1 rfl s.vec
  frame := D.move_frame _ _ s.frame
  valid := s.valid.of_related ⟨Q, 𝟙 Q, i,
    ConcreteCategory.congr_hom (A.obj.map_id (op Q.1)) _⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Restricting a basis along a morphism of source
neighborhoods leaves its target vector unchanged. -/
theorem target_restrict (s : D.BasisAt f b p P) (i : Q ⟶ P) :
    (s.restrict i).target = s.target := by
  have e : s.basis.src.Ratio (s.restrict i).basis.src 1 := by
    refine ⟨Q, i, 𝟙 Q, A.obj.map i.1.op s.label, rfl, ?_, 1, ?_, map_one _⟩
    · exact ConcreteCategory.congr_hom (A.obj.map_id (op Q.1)) _
    · rw [one_smul]
      exact D.move_id _
  exact (s.basis.vec_ratio _ e).trans (one_smul _ _)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Pull a basis on `P` back along a map of tests
`i` with `i ≫ p = q`, using the pulled-back neighborhood of the composite test. -/
def pull (s : D.BasisAt f b p P) (i : Z ⟶ Y) (e : i ≫ p = q) :
    D.BasisAt f b q ((Neighborhood.pull i
      (show i ≫ (p ≫ V.hom) ≫ f = (q ≫ V.hom) ≫ f by rw [← e]; simp)).obj P) :=
  ⟨s.label, s.vec, s.frame, s.valid.pull i e⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Restriction of the target vector along a map
of tests gives the target vector of the pulled-back basis. -/
theorem target_pull (s : D.BasisAt f b p P) (i : Z ⟶ Y) (e : i ≫ p = q) :
    TestSection.res i e s.target = (s.pull i e).target := s.basis.vec_pull i e

end BasisAt

omit [HasInverseImage f] in
/-- Two neighborhoods have a common refinement by `IsCofilteredOrEmpty.cone_objs`
and `Functor.isCofiltered_elements`. -/
theorem common_neighborhood {p : Y ⟶ X} (P Q : Neighborhood p) :
    ∃ R : Neighborhood p, Nonempty (R ⟶ P) ∧ Nonempty (R ⟶ Q) := by
  let : IsCofiltered (Neighborhood p) := Functor.isCofiltered_elements _
  obtain ⟨R, i, j, _⟩ := IsCofilteredOrEmpty.cone_objs P Q
  exact ⟨R, ⟨i⟩, ⟨j⟩⟩

variable (D f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a label and a test over its chart, every
point of the test has an étale neighborhood on which the restricted test admits a basis for that
label on some source neighborhood. -/
theorem local_basis (b : Label ((monoidPullback f).obj A) V) (p : Y ⟶ V.left) (y : Y) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), Etale i ∧ y ∈ Set.range i ∧
      ∀ q : Z ⟶ V.left, i ≫ p = q → ∃ P, Nonempty (D.BasisAt f b q P) := by
  obtain ⟨Z, i, hi, hy, s, hs⟩ := D.local_presentation f b p y
  refine ⟨Z, i, hi, hy, ?_⟩
  rintro _ rfl
  exact ⟨s.chart, ⟨⟨s.label, s.vec, s.frame, hs⟩⟩⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two labels on the same chart and a test
over it, étale locally at each test point both labels admit bases on a single source
neighborhood of the restricted test. -/
theorem local_two (a b : Label ((monoidPullback f).obj A) V) (p : Y ⟶ V.left) (y : Y) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), Etale i ∧ y ∈ Set.range i ∧
      ∀ q : Z ⟶ V.left, i ≫ p = q → ∃ P, Nonempty (D.BasisAt f a q P) ∧
        Nonempty (D.BasisAt f b q P) := by
  obtain ⟨W, j, hj, ⟨w, hw⟩, H⟩ := D.local_basis f a p y
  obtain ⟨P, ⟨s⟩⟩ := H _ rfl
  obtain ⟨Z, i, hi, ⟨z, hz⟩, K⟩ := D.local_basis f b (j ≫ p) w
  refine ⟨Z, i ≫ j, inferInstance, ⟨z, by rw [Scheme.Hom.comp_apply, hz, hw]⟩, ?_⟩
  intro q e
  have d := (Category.assoc i j p).symm.trans e
  obtain ⟨Q, ⟨t⟩⟩ := K _ d
  obtain ⟨R, ⟨u⟩, ⟨v⟩⟩ := common_neighborhood (s.pull i d).basis.src.chart Q
  exact ⟨R, ⟨(s.pull i d).restrict u⟩, ⟨t.restrict v⟩⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For three labels on the same chart and a test
over it, étale locally at each test point all three labels admit bases on a single source
neighborhood of the restricted test. -/
theorem local_three (a b c : Label ((monoidPullback f).obj A) V) (p : Y ⟶ V.left) (y : Y) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Y), Etale i ∧ y ∈ Set.range i ∧
      ∃ P, Nonempty (D.BasisAt f a (i ≫ p) P) ∧ Nonempty (D.BasisAt f b (i ≫ p) P) ∧
        Nonempty (D.BasisAt f c (i ≫ p) P) := by
  obtain ⟨W, j, hj, ⟨w, hw⟩, H⟩ := D.local_two f a b p y
  obtain ⟨P, ⟨s⟩, ⟨t⟩⟩ := H _ rfl
  obtain ⟨Z, i, hi, ⟨z, hz⟩, K⟩ := D.local_basis f c (j ≫ p) w
  have d := (Category.assoc i j p).symm
  obtain ⟨Q, ⟨l⟩⟩ := K _ d
  obtain ⟨R, ⟨u⟩, ⟨v⟩⟩ := common_neighborhood (s.pull i d).basis.src.chart Q
  exact ⟨Z, i ≫ j, inferInstance, ⟨z, by rw [Scheme.Hom.comp_apply, hz, hw]⟩, R,
    ⟨(s.pull i d).restrict u⟩, ⟨(t.pull i d).restrict u⟩, ⟨l.restrict v⟩⟩

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
