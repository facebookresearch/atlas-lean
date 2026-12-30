/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFInverseStructure

/-!
# Evaluating chart sections along a lift

When a test lifts through another chart, the reindexing isomorphism lets us read its
sections in the new chart. This operation respects composition and multiplication.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {U W R : X.Etale} {a b : Label A U} {c d : Label A W}
  {p : Y ⟶ U.left} {q : Y ⟶ W.left}

open TestSection CoherentCurveLinearSeries GeometricHiggsFamilies
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons

/-- When the chart arrow `i : W ⟶ U` restricts `a` to `c` and `q ≫ i.left = p`, factor a test
section at `a` through `i.left` and reindex it to a section at `c` on `q`. -/
def readSection (D : Structure A) (i : W ⟶ U) (h : A.obj.map i.op a = c)
    (q : Y ⟶ W.left) (e : q ≫ i.left = p)
    (x : TestSection ((D.chart U).module a) p) :
    TestSection ((D.chart W).module c) q :=
  TestSection.map q ((D.reindex i a).hom ≫ eqToHom (congrArg (D.chart W).module h))
    (factor i.left q e x)

/-- For a test factoring through a chart arrow restricting `a` to `c`, reading test sections of
the line at `a` on the smaller chart is injective. -/
theorem read_injective (D : Structure A) (i : W ⟶ U) (h : A.obj.map i.op a = c)
    (e : q ≫ i.left = p) : Function.Injective (D.readSection i h q e) :=
  (TestSection.map_injective q _).comp (factor_injective _ i.left q e)

/-- Given a test factoring through a chart arrow restricting `a` to `c`, every global frame at
`c` evaluates to the reading of some test frame at `a`. -/
theorem exists_read (D : Structure A) (i : W ⟶ U) (h : A.obj.map i.op a = c)
    (e : q ≫ i.left = p) {s : D.Sections c} (hs : IsFrameOn s ⊤) :
    ∃ x : TestSection ((D.chart U).module a) p,
      IsFrameOn x ⊤ ∧ D.readSection i h q e x = eval q le_rfl s := by
  let m := compare ((D.chart U).module a) q e
  let l := (pullback q).mapIso (D.reindex i a ≪≫ eqToIso (congrArg (D.chart W).module h))
  let g := m.symm ≪≫ l
  let y := eval q (U := ⊤) le_rfl s
  refine ⟨g.inv.app ⊤ y, isFrameOn_iso_app g.inv (frame_eval q le_rfl hs), ?_⟩
  change g.hom.app ⊤ (g.inv.app ⊤ y) = y
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id]
  rfl

/-- For a test factoring through a chart arrow with the prescribed label restriction, reading a
section commutes with scaling by a global function on the test. -/
theorem read_smul (i : W ⟶ U) (h : A.obj.map i.op a = c) (e : q ≫ i.left = p)
    (r : Γ(Y, ⊤)) (x : TestSection ((D.chart U).module a) p) :
    D.readSection i h q e (r • x) = r • D.readSection i h q e x := by
  unfold readSection
  rw [factor_smul, TestSection.map_smul]

/-- For a test factoring through a chart arrow restricting `a` to `c`, reading the evaluation of
a section at `a` gives the evaluation of the section moved to `c`. -/
theorem read_eval (D : Structure A) (i : W ⟶ U) (h : A.obj.map i.op a = c)
    (e : q ≫ i.left = p) (s : D.Sections a) :
    D.readSection i h q e (eval p le_rfl s) = eval q le_rfl (D.move i h s) := by
  have k := factor_res q e (eval i.left (U := ⊤) le_rfl s)
  rw [res_eval] at k
  unfold readSection move
  rw [k]
  exact map_eval _ _ _ _

/-- If a test factors through a chart arrow with the prescribed label restriction, reading a
test section there commutes with restriction along a further map of tests. -/
theorem read_res (i : W ⟶ U) (h : A.obj.map i.op a = c) (e : q ≫ i.left = p)
    (x : TestSection ((D.chart U).module a) p) (g : Z ⟶ Y) {r : Z ⟶ U.left} (l : g ≫ p = r) :
    res g rfl (D.readSection i h q e x) =
      D.readSection i h (g ≫ q) (by rw [Category.assoc, e, l]) (res g l x) := by
  unfold readSection
  rw [← map_res, res_factor q e g l]

/-- For composable chart arrows with successive label restrictions and a test factoring through
both, reading a section successively agrees with reading it along the composite. -/
theorem read_comp (i : W ⟶ U) (j : R ⟶ W) {r : Y ⟶ R.left}
    (h : A.obj.map i.op a = c) {v : Label A R} (k : A.obj.map j.op c = v)
    (e : q ≫ i.left = p) (d : r ≫ j.left = q) (x : TestSection ((D.chart U).module a) p) :
    D.readSection j k r d (D.readSection i h q e x) =
      D.readSection (j ≫ i) (by rw [mapComposition, h, k]) r
        (show r ≫ j.left ≫ i.left = p by rw [← Category.assoc, d, e]) x := by
  subst c v q
  have hf : TestSection.map r ((pullbackComp j.left i.left).inv.app ((D.chart U).module a))
      (factor (j ≫ i).left r ((Category.assoc r j.left i.left).symm.trans e) x) =
      factor j.left r rfl (factor i.left (r ≫ j.left) e x) :=
    factor_comp i.left j.left r e x
  unfold readSection
  rw [D.composition, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
  simp only [eqToHom_refl, Category.comp_id, TestSection.map_comp, hf, map_factor]

/-- For a test factoring through a chart arrow that restricts both labels as specified, reading
the product of two test sections gives the product of their readings on the smaller chart. -/
theorem read_prod (i : W ⟶ U) (h : A.obj.map i.op a = c) (k : A.obj.map i.op b = d)
    (e : q ≫ i.left = p)
    (x : TestSection ((D.chart U).module a) p) (y : TestSection ((D.chart U).module b) p) :
    D.readSection i (by rw [map_mul, h, k] : A.obj.map i.op (a*b) = c*d) q e
        (TestSection.map p ((D.chart U).multiplication a b).hom (pair x y)) =
      TestSection.map q ((D.chart W).multiplication c d).hom
        (pair (D.readSection i h q e x) (D.readSection i k q e y)) := by
  subst c d
  unfold readSection
  rw [← map_factor, ← TestSection.map_comp, ← Category.assoc, D.reindex_multiplication,
    Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
  simp only [eqToHom_refl, Category.comp_id, TestSection.map_comp, factor_pair, map_pair]

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
