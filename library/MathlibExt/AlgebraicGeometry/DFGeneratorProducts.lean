/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFGeneratorComparison

/-!
# Multiplicativity of the generator isomorphisms

Choose two frames over a single refinement of the generator chart. Evaluating the
original product in this chart sends the tensor of the two frames to the product frame.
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
  {f : T ⟶ X} [HasInverseImage f] {U W : X.Etale} {a b : Label A U}
  {p : Y ⟶ ((etaleBaseChange f).obj U).left}

open TestSection CoherentCurveLinearSeries GeometricHiggsFamilies
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons

open Neighborhood

variable {P Q : Neighborhood ((p ≫ ((etaleBaseChange f).obj U).hom) ≫ f)}

private theorem generator_product_frame (i : P ⟶ origin f U p)
    (s : D.BasisAt f (generator f A U a) p P)
    (t : D.BasisAt f (generator f A U b) p P)
    (h : A.obj.map i.1.op a = s.label) (k : A.obj.map i.1.op b = t.label)
    {x : TestSection ((D.chart U).module a) (p ≫ projection f U)}
    {y : TestSection ((D.chart U).module b) (p ≫ projection f U)}
    (hx : IsFrameOn x ⊤) (hy : IsFrameOn y ⊤)
    (ex : D.readSection i.1 h P.base (fac i) x = eval P.base le_rfl s.vec)
    (ey : D.readSection i.1 k P.base (fac i) y = eval P.base le_rfl t.vec) :
    TestSection.map p (D.generatorIso f U (a * b)).hom
      (factor (projection f U) p rfl
        (TestSection.map _ ((D.chart U).multiplication a b).hom (pair x y))) =
    TestSection.map p (eqToHom (congrArg (D.inverseLine f (V := (etaleBaseChange f).obj U))
      (map_mul (generator f A U) a b).symm)) (s.prod t).target := by
  have d : A.obj.map i.1.op (a * b) = s.label * t.label := by rw [map_mul, h, k]
  let u := generatorBasis (D := D) (a * b) i d (s.prod t).frame
  have hh := read_prod (D := D) (U := U) (p := p ≫ projection f U) i.1 h k (fac i) x y
  rw [ex, ey, pair_eval, map_eval] at hh
  exact (generator_apply i u d (map_frame _ _ (frame_pair hx hy)) hh).trans
    ((s.prod t).target_cast u (map_mul (generator f A U) a b).symm rfl rfl).symm

variable (D f)

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the generator comparison at one followed by the
inverse-image unit isomorphism agrees with the pulled-back source unit via preservation of one
and the structure module comparison. -/
theorem generator_unit (U : X.Etale) :
    (D.generatorIso f U 1).hom ≫ eqToHom
      (congrArg (D.inverseLine f (V := (etaleBaseChange f).obj U))
        (map_one (generator f A U))) ≫ (D.inverseUnit f ((etaleBaseChange f).obj U)).hom =
    (pullback (projection f U)).map (D.chart U).unit.hom ≫
      (pullbackStructureModuleIso (projection f U)).hom := by
  rw [← Category.assoc (D.generatorIso f U 1).hom]
  apply unit_of_section _ _ _ _ _ (D.chart U).unit_section (D.inverse_unit_section f _)
  rw [← Category.assoc, generator_section, D.section_cast f (map_one (generator f A U))]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. On two source labels, pulled-back
multiplication followed by the generator comparison agrees with the tensor of the generator
comparisons followed by inverse-image multiplication, via the tensor comparison and preservation
of label products. -/
theorem generator_multiplication (U : X.Etale) (a b : Label A U) :
    (pullback (projection f U)).map ((D.chart U).multiplication a b).hom ≫
      (D.generatorIso f U (a * b)).hom =
    ((nativePullbackTensor (projection f U)).comparison
        ((D.chart U).module a) ((D.chart U).module b)).hom ≫
      tensorMap (D.generatorIso f U a).hom (D.generatorIso f U b).hom ≫
      (D.inverseMultiplication f (generator f A U a) (generator f A U b)).hom ≫
      eqToHom (congrArg (D.inverseLine f (V := (etaleBaseChange f).obj U))
        (map_mul (generator f A U) a b).symm) := by
  apply FrameEquations.hom_ext (D.isLine_inverseLine f _)
  intro Y p y
  obtain ⟨Z, l, hl, hz, P, i, ⟨s, hs⟩, ⟨t, ht⟩⟩ := D.generator_cover f a b p y
  let q := l ≫ p
  obtain ⟨x, hx, ex⟩ := D.exists_read (U := U) (p := q ≫ projection f U)
    i.1 (a := a) rfl (fac i) hs
  obtain ⟨z, hz', ez⟩ := D.exists_read (U := U) (p := q ≫ projection f U)
    i.1 (a := b) rfl (fac i) ht
  let S := generatorBasis (D := D) a i rfl hs
  let T := generatorBasis (D := D) b i rfl ht
  refine ⟨Z, l, hl, hz, _, factor_frame q (rfl : q ≫ projection f U = _)
    (frame_pair hx hz'), ?_⟩
  rw [TestSection.map_comp, map_factor,
    TestSection.map_comp _ ((nativePullbackTensor _).comparison _ _).hom,
    factor_pair, TestSection.map_comp _ (tensorMap _ _), map_pair,
    generator_apply i S rfl hx ex, generator_apply i T rfl hz' ez,
    TestSection.map_comp _ (D.inverseMultiplication _ _ _).hom, S.mult_apply]
  exact generator_product_frame i S T rfl rfl hx hz' ex ez

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
