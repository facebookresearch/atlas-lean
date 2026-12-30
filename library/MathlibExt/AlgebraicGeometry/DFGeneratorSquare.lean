/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFGeneratorProducts

/-!
# The cartesian comparison on generators

The projection square changes the factorization of a test. Compute the two paths on
one source chart by evaluating a section first along the composite source map and
then along the two successive maps.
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

open Neighborhood DeligneFaltingsInverseImages

omit [HasInverseImage f] in
private theorem factor_forward {L : X.Modules} (i : T ⟶ X) (j : Y ⟶ T) (a : Z ⟶ Y)
    {q : Z ⟶ X} (e : (a ≫ j) ≫ i = q) (x : TestSection L q) :
    TestSection.map a ((pullbackComp j i).hom.app L)
      (factor j a rfl (factor i (a ≫ j) e x)) =
      factor (j ≫ i) a ((Category.assoc a j i).symm.trans e) x := by
  rw [← factor_comp i j a e, ← TestSection.map_comp, Iso.inv_hom_id_app, TestSection.map_id]

omit [HasInverseImage f] in
private theorem factor_eq {L : X.Modules} {i j : T ⟶ X} (e : i = j)
    (a : Y ⟶ T) {q : Y ⟶ X} (h : a ≫ i = q) (x : TestSection L q) :
    TestSection.map a (eqToHom (congrArg (fun g => (pullback g).obj L) e))
      (factor i a h x) = factor j a (by rw [← e, h]) x := by
  subst j
  rw [eqToHom_refl, TestSection.map_id]

variable {p : Y ⟶ ((etaleBaseChange f).obj W).left}

omit [HasInverseImage f] in
/-- Precompose `DeligneFaltingsInverseImages.projection_naturality` with a test map. -/
private theorem projection_square (i : W ⟶ U) (p : Y ⟶ ((etaleBaseChange f).obj W).left) :
    (p ≫ projection f W) ≫ i.left =
      (p ≫ ((etaleBaseChange f).map i).left) ≫ projection f U := by
  rw [Category.assoc p, Category.assoc p, projection_naturality]

variable {P : Neighborhood ((p ≫ ((etaleBaseChange f).obj W).hom) ≫ f)}

omit [HasInverseImage f] in
private theorem lift_square (i : W ⟶ U) (j : P ⟶ origin f W p) :
    P.base ≫ (j.1 ≫ i).left =
      (p ≫ ((etaleBaseChange f).map i).left) ≫ projection f U :=
  (Category.assoc P.base j.1.left i.left).symm.trans
    ((congrArg (· ≫ i.left) (fac j)).trans (projection_square i p))

/-- A frame in a refinement of the smaller chart, evaluated in the larger chart. -/
private theorem generator_square_frame (i : W ⟶ U) (j : P ⟶ origin f W p)
    (s : D.BasisAt f (generator f A W (A.obj.map i.op a)) p P)
    (h : A.obj.map j.1.op (A.obj.map i.op a) = s.label)
    {x : TestSection ((D.chart U).module a)
      ((p ≫ ((etaleBaseChange f).map i).left) ≫ projection f U)}
    (hx : IsFrameOn x ⊤)
    (he : D.readSection (j.1 ≫ i) ((mapComposition A i j.1 a).trans h) P.base
      (lift_square i j) x = eval P.base le_rfl s.vec) :
    TestSection.map (p ≫ ((etaleBaseChange f).map i).left) (D.generatorIso f U a).hom
      (factor (projection f U) _ rfl x) =
        (s.basis.up _ (generator_naturality f A i a) rfl).vec := by
  let t := s.basis.up _ (generator_naturality f A i a) rfl
  let q := p ≫ ((etaleBaseChange f).map i).left
  let k : t.src.chart ⟶ origin f U q := arrow _ (j.1 ≫ i)
    ((congrArg (· ≫ (j.1 ≫ i).left) (Category.id_comp P.base)).trans (lift_square i j))
  let S : D.BasisAt f (generator f A U a) q t.src.chart :=
    ⟨s.label, s.vec, s.frame, t.valid⟩
  refine generator_apply k S ((mapComposition A i j.1 a).trans h) hx ?_
  have H := read_res (j.1 ≫ i) ((mapComposition A i j.1 a).trans h)
    (lift_square i j) x (𝟙 Y) (Category.id_comp _)
  rw [he, res_eval, res_id] at H
  exact H.symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a source chart arrow, pulling back
reindexing and then comparing at the restricted generator agrees with comparing first and
reindexing along the base-changed arrow, via the pullback composition comparisons, projection
naturality, and generator naturality. -/
theorem generator_cartesian (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (i : W ⟶ U) (a : Label A U) :
    (pullback (projection f W)).map (D.reindex i a).hom ≫
      (D.generatorIso f W (A.obj.map i.op a)).hom =
    (pullbackComp (projection f W) i.left).hom.app ((D.chart U).module a) ≫
      eqToHom (congrArg (fun g => (pullback g).obj ((D.chart U).module a))
        (projection_naturality f i).symm) ≫
      (pullbackComp ((etaleBaseChange f).map i).left (projection f U)).inv.app
        ((D.chart U).module a) ≫
      (pullback ((etaleBaseChange f).map i).left).map (D.generatorIso f U a).hom ≫
      (D.inverseReindex f ((etaleBaseChange f).map i) (generator f A U a)).hom ≫
      eqToHom (congrArg (D.inverseLine f (V := (etaleBaseChange f).obj W))
        (generator_naturality f A i a)) := by
  apply FrameEquations.hom_ext (D.isLine_inverseLine f _)
  intro Y p y
  let b := A.obj.map i.op a
  let l := (etaleBaseChange f).map i
  obtain ⟨Z, k, hk, hy, P, j, ⟨s, hs⟩, _⟩ := D.generator_cover f b b p y
  let q := k ≫ p
  have e := projection_square i q
  let d := mapComposition A i j.1 a
  obtain ⟨x, hx, he⟩ := D.exists_read (U := U) (a := a)
    (j.1 ≫ i) d (lift_square i j) hs
  let t := generatorBasis (D := D) b j rfl hs
  let v := TestSection.map (q ≫ projection f W) (D.reindex i a).hom
    (factor i.left (q ≫ projection f W) e x)
  have hv : D.readSection j.1 (a := b) rfl P.base (fac j) v =
      eval P.base le_rfl t.vec := by
    have h := read_comp i j.1 (a := a) rfl rfl e (fac j) x
    rw [he] at h
    unfold readSection at h
    rw [eqToHom_refl, Category.comp_id] at h
    exact h
  have hL := generator_apply j t rfl (map_frame _ (D.reindex i a).hom
    (factor_frame _ e hx)) hv
  have hR := generator_square_frame i j t rfl hx he
  refine ⟨Z, k, hk, hy, _, factor_frame q (rfl : q ≫ projection f W = _)
    (factor_frame _ e hx), ?_⟩
  rw [TestSection.map_comp, map_factor, hL, TestSection.map_comp, factor_forward,
    TestSection.map_comp, factor_eq (projection_naturality f i).symm, TestSection.map_comp,
    factor_comp (projection f U) l.left q rfl,
    TestSection.map_comp _ ((pullback _).map _), map_factor, hR]
  exact (t.basis.reindex_apply l (generator_naturality f A i a) rfl).symm

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the inverse-image object with its required
comparisons on all source generators. -/
def inverseData (D : Structure A) (f : T ⟶ X) [HasInverseImage f] :
    PullbackData D f where
  pulled := D.inverseStructure f
  tensorPullback U := nativePullbackTensor (projection f U)
  comparison := D.generatorIso f
  section_eq := D.generator_section f
  unit := D.generator_unit f
  multiplication := D.generator_multiplication f
  cartesian i := D.generator_cartesian f i

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
