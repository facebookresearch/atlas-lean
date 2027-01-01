/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFChartEvaluation

/-!
# Frames of the inverse image on generators

A test over a base-changed chart has a canonical source neighborhood. Refine it on
the source to find simultaneous frames. On the target these present the generators.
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

/-- The lift of a test to the original source chart. -/
def origin (f : T ⟶ X) (U : X.Etale) (p : Y ⟶ ((etaleBaseChange f).obj U).left) :
    Neighborhood ((p ≫ ((etaleBaseChange f).obj U).hom) ≫ f) :=
  ofMap (U := U) (p ≫ projection f U) (by
    rw [Category.assoc, Category.assoc]
    exact congrArg (p ≫ ·) CategoryTheory.Limits.pullback.condition)

variable {P Q : Neighborhood ((p ≫ ((etaleBaseChange f).obj U).hom) ≫ f)}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. A label `c` obtained by restricting `a` along
a refinement of the original neighborhood presents the generator of `a` on the test. -/
theorem presents_generator (a : Label A U) (i : P ⟶ origin f U p)
    {c : Label A P.1} (e : A.obj.map i.1.op a = c) :
    Presents f (generator f A U a) p ⟨P, c⟩ := by
  subst c
  let R := origin f U p
  have h : Presents f (generator f A U a) p ⟨R, a⟩ := by
    let t := atTest (generator f A U a) p
    refine ⟨t.chart, toChange f _ (𝟙 _) ?_, 𝟙 _, rfl⟩
    change p ≫ 𝟙 _ ≫ projection f U = p ≫ projection f U
    rw [Category.id_comp]
  exact h.of_related ⟨P, 𝟙 _, i, ConcreteCategory.congr_hom (A.obj.map_id (op P.1)) _⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given a refinement `i` of the original
neighborhood of a test on the base-changed chart, a label `c` equal to the restriction of `a`
along `i` and a global frame of the line at `c` determine a basis for the generator of `a` on
that refinement. -/
def generatorBasis (a : Label A U) (i : P ⟶ origin f U p)
    {c : Label A P.1} (e : A.obj.map i.1.op a = c)
    {s : D.Sections c} (hs : IsFrameOn s ⊤) : D.BasisAt f (generator f A U a) p P :=
  ⟨c, s, hs, presents_generator a i e⟩

omit [HasInverseImage f] in
private theorem source_pair (D : Structure A) (a b : Label A U) (x : U.left) :
    ∃ (W : X.Etale) (i : W ⟶ U), x ∈ Set.range i.left ∧
      (∃ s : D.Sections (A.obj.map i.op a), IsFrameOn s ⊤) ∧
      (∃ t : D.Sections (A.obj.map i.op b), IsFrameOn t ⊤) := by
  obtain ⟨W, i, ⟨w, hw⟩, s, hs⟩ := D.exists_framed_chart a x
  obtain ⟨R, j, ⟨r, hr⟩, ht⟩ := D.exists_framed_chart (A.obj.map i.op b) w
  refine ⟨R, j ≫ i, ⟨r, ?_⟩, ⟨_, D.move_frame j (mapComposition A i j a).symm hs⟩, ?_⟩
  · change i.left (j.left r) = x
    rw [hr, hw]
  · rw [mapComposition]
    exact ht

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Given two labels on a source chart and a test
over its base change, étale locally at each test point there is a common refinement of the
original neighborhood on which both restricted lines admit global frames. -/
theorem generator_cover (D : Structure A) (f : T ⟶ X) [HasInverseImage f] (a b : Label A U)
    (p : Y ⟶ ((etaleBaseChange f).obj U).left) (y : Y) :
    ∃ (Z : Scheme.{u}) (k : Z ⟶ Y), Etale k ∧ y ∈ Set.range k ∧
      ∃ (P : Neighborhood (((k ≫ p) ≫ ((etaleBaseChange f).obj U).hom) ≫ f))
        (i : P ⟶ origin f U (k ≫ p)), (∃ s : D.Sections (A.obj.map i.1.op a), IsFrameOn s ⊤) ∧
          (∃ t : D.Sections (A.obj.map i.1.op b), IsFrameOn t ⊤) := by
  obtain ⟨W, i, hi, hs, ht⟩ := D.source_pair a b ((p ≫ projection f U) y)
  obtain ⟨Z, k, hk, hy, w, hw⟩ := i.left.etale_lift (p ≫ projection f U) y hi
  let R := origin f U (k ≫ p)
  have e : w ≫ i.left = R.base := hw.symm.trans (Category.assoc k p _).symm
  have l : w ≫ W.hom = ((k ≫ p) ≫ ((etaleBaseChange f).obj U).hom) ≫ f := by
    rw [← show i.left ≫ U.hom = W.hom from Over.w i.hom, ← Category.assoc, e]
    exact over R
  exact ⟨Z, k, hk, hy, ofMap (U := W) w l, arrow _ i e, hs, ht⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Let `s` and `t` present the same generator of
`a`, with both source labels equal to the restriction of `a` along the same refinement `i` of
the original neighborhood. If `x` and `y` read along `i` as the evaluations of the respective
frames of `s` and `t`, there is a global function `r` on the test with both `y = r • x` and
`t.target = r • s.target`. -/
theorem generator_agree (i : P ⟶ origin f U p)
    (s t : D.BasisAt f (generator f A U a) p P)
    (h : A.obj.map i.1.op a = s.label) (k : A.obj.map i.1.op a = t.label)
    {x y : TestSection ((D.chart U).module a) (p ≫ projection f U)}
    (hx : D.readSection i.1 h P.base (fac i) x = eval P.base le_rfl s.vec)
    (hy : D.readSection i.1 k P.base (fac i) y = eval P.base le_rfl t.vec) :
    ∃ r : Γ(Y, ⊤), y = r • x ∧ t.target = r • s.target := by
  let e := h.symm.trans k
  obtain ⟨r, hr⟩ := (isFrameOn_iso_app
    (eqToHom (congrArg (D.chart P.1).module e)) s.frame).bijective_self.2 t.vec
  refine ⟨_, ?_, s.target_scale t e hr.symm⟩
  rcases s with ⟨l, s, hs, ls⟩
  rcases t with ⟨m, t, ht, lt⟩
  dsimp only at h k
  subst l m
  change r • s = t at hr
  change D.readSection i.1 rfl P.base (fac i) x = eval P.base le_rfl s at hx
  change D.readSection i.1 rfl P.base (fac i) y = eval P.base le_rfl t at hy
  apply D.read_injective i.1 rfl (fac i)
  rw [hy, read_smul, hx, ← hr, eval_smul]
  exact congrArg (fun z : Γ(Y, ⊤) => z • _) (ConcreteCategory.congr_hom
    (P.base.appLE_eq_app (U := ⊤)) r)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If a section reads on a source refinement as
the evaluation of the frame of a generator basis with the prescribed restricted label, then on
every further refinement the label equality and reading equation hold for the restricted basis. -/
theorem generator_restrict (i : P ⟶ origin f U p)
    (s : D.BasisAt f (generator f A U a) p P)
    (h : A.obj.map i.1.op a = s.label)
    {x : TestSection ((D.chart U).module a) (p ≫ projection f U)}
    (hx : D.readSection i.1 h P.base (fac i) x = eval P.base le_rfl s.vec) (j : Q ⟶ P) :
    ∃ e : A.obj.map (j ≫ i).1.op a = (s.restrict j).label,
      D.readSection (j ≫ i).1 e Q.base (fac (j ≫ i)) x =
        eval Q.base le_rfl (s.restrict j).vec := by
  have he := read_comp i.1 j.1 h rfl (fac i) (fac j) x
  rw [hx, read_eval] at he
  exact ⟨(mapComposition A i.1 j.1 _).trans (congrArg (A.obj.map j.1.op) h), he.symm⟩

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
