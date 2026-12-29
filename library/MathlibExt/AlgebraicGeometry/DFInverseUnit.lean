/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFInverseMultiplication
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartSections

/-!
# The unit of an inverse-image chart

The distinguished section at label one is the image of the canonical source frame.
It is therefore a frame on every test and gives the inverse of the unit isomorphism.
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

open TestSection CoherentCurveLinearSeries GeometricHiggsFamilies
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons

/-- The unit section is the inverse of the unit isomorphism by `Iso.comp_hom_eq_id`
and `DeligneFaltingsChart.unit_section`. -/
theorem source_one (D : Structure A) (U : X.Etale) :
    (D.chart U).sectionMap 1 = (D.chart U).unit.inv := by
  exact (D.chart U).unit.comp_hom_eq_id.mp (D.chart U).unit_section

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the basis of the unit label on any source
neighborhood of a test, with source label one and frame given by its distinguished section. -/
def BasisAt.unit (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    {V : T.Etale} {p : Y ⟶ V.left} (P : Neighborhood ((p ≫ V.hom) ≫ f)) :
    D.BasisAt f (1 : Label ((monoidPullback f).obj A) V) p P where
  label := 1
  vec := value ((D.chart P.1).sectionMap 1)
  frame := by
    rw [source_one]
    exact isFrameOn_iso_app _ (frame_one _)
  valid := presents_one P

private theorem BasisAt.unit_weight (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    {V : T.Etale} {p : Y ⟶ V.left} (P : Neighborhood ((p ≫ V.hom) ≫ f)) :
    (unit D f P).basis.src.weight = 1 := by
  let s := (unit D f P).basis.src
  have e : s.coord = 1 :=
    s.frame.bijective_self.1 (s.coord_spec.trans (one_smul _ s.vec).symm)
  exact (congrArg s.chart.base.appTop e).trans (map_one _)

private theorem BasisAt.unit_eval (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    {V : T.Etale} {p : Y ⟶ V.left} (P : Neighborhood ((p ≫ V.hom) ≫ f)) :
    eval p le_rfl (value (D.inverseSection f (1 : Label ((monoidPullback f).obj A) V))) =
      (unit D f P).target := by
  rw [(unit D f P).eval_section, unit_weight, one_smul]

variable (D f)

private def unitMatch (V : T.Etale) :
    FrameMatch (structureModule V.left)
      (D.inverseLine f (1 : Label ((monoidPullback f).obj A) V)) where
  holds p s t := s = one p ∧ t = eval p le_rfl (value (D.inverseSection f (V := V) 1))
  cover p y := ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, _, _, rfl, rfl⟩
  frames := by
    rintro Y p _ _ ⟨rfl, rfl⟩
    let q := (p ≫ V.hom) ≫ f
    let P := Neighborhood.ofMap (U := Scheme.Etale.mk (𝟙 X)) q (Category.comp_id q)
    rw [BasisAt.unit_eval D f P]
    exact ⟨one_frame _, (BasisAt.unit D f P).target_frame⟩
  stable := by
    rintro Y Z p _ _ ⟨rfl, rfl⟩ i
    exact ⟨res_one i rfl, res_eval i rfl le_rfl _⟩
  agree := by
    rintro Y p _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨1, (one_smul _ _).symm, (one_smul _ _).symm⟩

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the distinguished section morphism of the
inverse-image line at the unit label is an isomorphism on every target chart. -/
theorem isIso_inverseSection_one (V : T.Etale) :
    IsIso (D.inverseSection f (1 : Label ((monoidPullback f).obj A) V)) := by
  let E := D.unitMatch f V
  let e := E.iso (DeligneFaltingsCategories.DivisorObject.structureLine V.left)
    (D.isLine_inverseLine f _)
  have h : D.inverseSection f (V := V) 1 = e.hom := by
    refine E.hom_ext ?_ (D.isLine_inverseLine f _)
    rintro Y p _ _ ⟨rfl, rfl⟩
    exact (map_section p _).trans (E.iso_apply _ _ ⟨rfl, rfl⟩).symm
  rw [h]
  infer_instance

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the trivialization of the inverse-image line at
the unit label given by inverting its distinguished section morphism. -/
def inverseUnit (V : T.Etale) :
    D.inverseLine f (1 : Label ((monoidPullback f).obj A) V) ≅ structureModule V.left :=
  have := D.isIso_inverseSection_one f V
  (asIso (D.inverseSection f (V := V) 1)).symm

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the distinguished section at the unit label
followed by the unit isomorphism is the identity of the structure module. -/
theorem inverse_unit_section (V : T.Etale) :
    D.inverseSection f (V := V) 1 ≫ (D.inverseUnit f V).hom = 𝟙 _ :=
  (D.inverseUnit f V).inv_hom_id

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. On any test with a chosen source neighborhood,
the unit isomorphism sends the target vector of the unit basis to the unit test section. -/
theorem BasisAt.unit_apply (P : Neighborhood ((p ≫ V.hom) ≫ f)) :
    TestSection.map p (D.inverseUnit f V).hom (unit D f P).target = one p := by
  rw [← unit_eval, ← map_section, ← TestSection.map_comp, inverse_unit_section,
    TestSection.map_id]

variable {D f}

private theorem source_unit_apply (D : Structure A) (U : X.Etale) :
    (D.chart U).unit.hom.app ⊤ (value ((D.chart U).sectionMap 1)) = (1 : Γ(U.left, ⊤)) := by
  rw [← value_comp, (D.chart U).unit_section]
  rfl

private theorem BasisAt.left (s : D.BasisAt f a p P) :
    TestSection.map p (eqToHom (congrArg (D.inverseLine f (V := V)) (one_mul a)))
      ((unit D f P).prod s).target = s.target := by
  apply target_cast _ _ (one_mul a) (one_mul s.label)
  have h := congrArg (fun φ => Hom.app φ ⊤
    (localTensor _ _ ⊤ (value ((D.chart P.1).sectionMap 1)) s.vec))
      ((D.chart P.1).left_unit s.label)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, localTensor_map, source_unit_apply,
    Hom.id_app, ConcreteCategory.id_apply, FractionDescent.leftUnit_elem, one_smul] at h
  exact h

private theorem BasisAt.right (s : D.BasisAt f a p P) :
    TestSection.map p (eqToHom (congrArg (D.inverseLine f (V := V)) (mul_one a)))
      (s.prod (unit D f P)).target = s.target := by
  apply target_cast _ _ (mul_one a) (mul_one s.label)
  have h := congrArg (fun φ => Hom.app φ ⊤
    (localTensor _ _ ⊤ s.vec (value ((D.chart P.1).sectionMap 1))))
      ((D.chart P.1).right_unit s.label)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, localTensor_map, source_unit_apply,
    Hom.id_app, ConcreteCategory.id_apply, FractionDescent.rightUnit_elem, one_smul] at h
  exact h

variable (D f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Multiplication by the inverse-image line at
one on the left agrees, after transport along `one_mul`, with trivializing the first factor and
applying the left tensor unit isomorphism. -/
theorem inverse_left_unit (a : Label ((monoidPullback f).obj A) V) :
    (D.inverseMultiplication f 1 a).hom ≫
      eqToHom (congrArg (D.inverseLine f (V := V)) (one_mul a)) =
    tensorMap (D.inverseUnit f V).hom (𝟙 (D.inverseLine f a)) ≫
      (tensorLeftUnit V.left (D.inverseLine f a)).hom := by
  apply FrameEquations.hom_ext (D.isLine_inverseLine f a)
  intro Y p y
  obtain ⟨Z, i, hi, hy, h⟩ := D.local_basis f a p y
  obtain ⟨P, ⟨s⟩⟩ := h _ rfl
  let u := BasisAt.unit D f P
  refine ⟨Z, i, hi, hy, _, frame_pair u.target_frame s.target_frame, ?_⟩
  rw [TestSection.map_comp, TestSection.map_comp, BasisAt.mult_apply, BasisAt.left, map_pair,
    BasisAt.unit_apply, TestSection.map_id, pair_left (D.isLine_inverseLine f a)]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Multiplication by the inverse-image line at
one on the right agrees, after transport along `mul_one`, with trivializing the second factor
and applying the right tensor unit isomorphism. -/
theorem inverse_right_unit (a : Label ((monoidPullback f).obj A) V) :
    (D.inverseMultiplication f a 1).hom ≫
      eqToHom (congrArg (D.inverseLine f (V := V)) (mul_one a)) =
    tensorMap (𝟙 (D.inverseLine f a)) (D.inverseUnit f V).hom ≫
      (tensorRightUnit V.left (D.inverseLine f a)).hom := by
  apply FrameEquations.hom_ext (D.isLine_inverseLine f a)
  intro Y p y
  obtain ⟨Z, i, hi, hy, h⟩ := D.local_basis f a p y
  obtain ⟨P, ⟨s⟩⟩ := h _ rfl
  let u := BasisAt.unit D f P
  refine ⟨Z, i, hi, hy, _, frame_pair s.target_frame u.target_frame, ?_⟩
  rw [TestSection.map_comp, TestSection.map_comp, BasisAt.mult_apply, BasisAt.right, map_pair,
    BasisAt.unit_apply, TestSection.map_id, pair_right (D.isLine_inverseLine f a)]

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
