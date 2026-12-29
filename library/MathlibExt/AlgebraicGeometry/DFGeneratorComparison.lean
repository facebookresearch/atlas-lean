/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFGeneratorFrames

/-!
# Comparison over each generator

Match frames on a refinement of the source chart. Any two refinements admit a common
one on which the two maps to the original chart coincide.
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

variable (D f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Match a frame factored through the projection
with a basis vector for the generator of `a` when, on a source refinement, the restricted label
is the basis label and the frame reads as the evaluation of its source vector. -/
def generatorMatch (U : X.Etale) (a : Label A U) :
    FrameMatch ((pullback (projection f U)).obj ((D.chart U).module a))
      (D.inverseLine f (generator f A U a)) where
  holds p x y := ∃ (P : Neighborhood ((p ≫ ((etaleBaseChange f).obj U).hom) ≫ f))
      (i : P ⟶ origin f U p) (s : D.BasisAt f (generator f A U a) p P)
      (h : A.obj.map i.1.op a = s.label)
      (v : TestSection ((D.chart U).module a) (p ≫ projection f U)),
      IsFrameOn v ⊤ ∧ D.readSection i.1 h P.base (fac i) v = eval P.base le_rfl s.vec ∧
      x = factor (projection f U) p rfl v ∧ y = s.target
  cover p y := by
    obtain ⟨Z, k, hk, hy, P, i, ⟨s, hs⟩, _⟩ := D.generator_cover f a a p y
    obtain ⟨v, hv, he⟩ := D.exists_read i.1 (a := a) rfl (fac i) hs
    exact ⟨Z, k, hk, hy, _, _, P, i, generatorBasis a i rfl hs, rfl, v, hv, he, rfl, rfl⟩
  frames := by
    rintro Y p _ _ ⟨P, i, s, h, v, hv, he, rfl, rfl⟩
    exact ⟨factor_frame _ _ hv, s.target_frame⟩
  stable := by
    rintro Y Z p _ _ ⟨P, i, s, h, v, hv, he, rfl, rfl⟩ k
    let t := s.pull k rfl
    let j : t.basis.src.chart ⟶ origin f U (k ≫ p) :=
      arrow _ i.1 (by
        change (k ≫ P.base) ≫ i.1.left = (k ≫ p) ≫ projection f U
        exact (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (fac i)).trans
          (Category.assoc k p (projection f U)).symm))
    let e := (Category.assoc k p (projection f U)).symm
    refine ⟨_, j, t, h, res k e v, res_frame k e hv, ?_, res_factor _ _ k e _, s.target_pull k rfl⟩
    have H := read_res i.1 h (fac i) v k e
    rw [he, res_eval] at H
    exact H.symm
  agree := by
    rintro Y p _ _ _ _ ⟨P, i, s, h, x, _, hx, rfl, rfl⟩ ⟨Q, j, t, k, y, _, hy, rfl, rfl⟩
    obtain ⟨R, u, v, e, _⟩ := common_pair i i j j
    obtain ⟨d, hd⟩ := generator_restrict j t k hy v
    have hh := generator_restrict i s h hx u
    rw [e] at hh
    obtain ⟨l', hl'⟩ := hh
    obtain ⟨r, hxy, hr⟩ := generator_agree _ _ _ l' d hl' hd
    rw [BasisAt.target_restrict, BasisAt.target_restrict] at hr
    exact ⟨r, by rw [hxy, factor_smul], hr⟩

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the isomorphism from the pullback of the line at
`a` along the projection of the base-changed chart to the inverse-image line at the generator of
`a`. -/
def generatorIso (U : X.Etale) (a : Label A U) :
    (pullback (projection f U)).obj ((D.chart U).module a) ≅
      D.inverseLine f (generator f A U a) :=
  (D.generatorMatch f U a).iso (((D.chart U).line a).pullback _) (D.isLine_inverseLine f _)

variable {D f}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If a refinement of the original neighborhood
restricts `a` to the basis label and a test frame reads there as the evaluation of the basis
frame, the generator comparison sends that frame factored through the projection to the target
vector. -/
theorem generator_apply (i : P ⟶ origin f U p)
    (s : D.BasisAt f (generator f A U a) p P) (h : A.obj.map i.1.op a = s.label)
    {x : TestSection ((D.chart U).module a) (p ≫ projection f U)} (hx : IsFrameOn x ⊤)
    (he : D.readSection i.1 h P.base (fac i) x = eval P.base le_rfl s.vec) :
    TestSection.map p (D.generatorIso f U a).hom (factor (projection f U) p rfl x) = s.target :=
  (D.generatorMatch f U a).iso_apply _ _ ⟨P, i, s, h, x, hx, he, rfl, rfl⟩

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the generator comparison sends the distinguished
section pulled back along the projection to the inverse-image section at the generator of the
label. -/
theorem generator_section (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (U : X.Etale) (a : Label A U) :
    pullbackSection (projection f U) ((D.chart U).sectionMap a) ≫ (D.generatorIso f U a).hom =
      D.inverseSection f (generator f A U a) := by
  apply value_injective
  rw [value_comp]
  apply TestSection.ext (D.isLine_inverseLine f _)
  intro Y p _ y
  obtain ⟨Z, k, hk, hy, P, i, ⟨s, hs⟩, _⟩ := D.generator_cover f a a p y
  obtain ⟨v, hv, he⟩ := D.exists_read i.1 (a := a) rfl (fac i) hs
  let t := generatorBasis (D := D) a i rfl hs
  have h : eval ((k ≫ p) ≫ projection f U) le_rfl (value ((D.chart U).sectionMap a)) =
      t.basis.src.weight • v := by
    apply D.read_injective i.1 rfl (fac i)
    refine (D.read_eval (U := U) i.1 (a := a) rfl (fac i)
      (value ((D.chart U).sectionMap a))).trans ?_
    rw [move_section, read_smul, he]
    have hc : t.basis.src.coord • t.basis.src.vec =
        value ((D.chart P.1).sectionMap (A.obj.map i.1.op a)) := t.basis.src.coord_spec
    refine (congrArg (eval P.base (U := ⊤) le_rfl) hc.symm).trans ?_
    refine (eval_smul P.base (U := ⊤) le_rfl t.basis.src.coord t.basis.src.vec).trans ?_
    exact congrArg (fun z : Γ(Z, ⊤) => z • eval P.base le_rfl s)
      (ConcreteCategory.congr_hom (P.base.appLE_eq_app (U := ⊤)) _)
  refine ⟨Z, k, hk, hy, ?_⟩
  rw [← map_eval, eval_pullbackSection _ _ _ rfl, h, factor_smul, TestSection.map_smul,
    generator_apply i t rfl hv he, t.eval_section]

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
