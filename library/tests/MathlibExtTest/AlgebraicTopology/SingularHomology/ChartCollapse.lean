/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ChartCollapse
import Mathlib.Data.ZMod.Basic

/-! # A chart collapse that kills one circle and preserves the other -/

noncomputable section

open AlgebraicTopology ChartCollapse CategoryTheory CategoryTheory.Limits Set Topology
open scoped OnePoint

namespace ChartCollapseTest

private abbrev T := TopCat.sphere.{0} 1
private abbrev V := Model 1
private abbrev b := sphereModel 1
private abbrev X := TopCat.of (T ⊕ T)
private instance instT2SphereOne : T2Space T :=
  inferInstanceAs (T2Space (ULift.{0} (Metric.sphere (0 : Model 2) 1)))
private instance instT2CircleSum : T2Space X := inferInstanceAs (T2Space (T ⊕ T))

private abbrev insert (v : V) : X := Sum.inl (b (v : OnePoint V))
private lemma openInsert : IsOpenEmbedding insert :=
  IsOpenEmbedding.inl.comp (b.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
private abbrev W := Set.range insert
private abbrev chart : W ≃ₜ V := openInsert.isEmbedding.toHomeomorph.symm
private abbrev q : X ⟶ T := sphereMap openInsert.isOpen_range chart
private abbrev left : T ⟶ X := TopCat.ofHom ⟨Sum.inl, continuous_inl⟩
private abbrev right : T ⟶ X := TopCat.ofHom ⟨Sum.inr, continuous_inr⟩

private lemma onLeft : left ≫ q = 𝟙 T := by
  apply TopCat.hom_ext; ext y
  obtain ⟨z, rfl⟩ := b.surjective y
  cases z using OnePoint.rec with
  | infty =>
    apply collapse_outside
    rintro ⟨v, hv⟩
    exact OnePoint.coe_ne_infty _ (b.injective (Sum.inl.inj hv))
  | coe v =>
    let x := openInsert.isEmbedding.toHomeomorph v
    exact (collapse_inside openInsert.isOpen_range chart b x).trans
      (congrArg (fun w : V => b (w : OnePoint V)) (chart.apply_symm_apply v))

private abbrev toPt : T ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
private abbrev pole : TopCat.of PUnit.{1} ⟶ T := TopCat.ofHom (ContinuousMap.const _ (b ∞))
private lemma onRight : right ≫ q = toPt ≫ pole := by
  apply TopCat.hom_ext; ext y
  apply collapse_outside
  rintro ⟨v, h⟩; exact Sum.inl_ne_inr (a := b (v : OnePoint V)) (b := y) h

private abbrev H := (singularHomologyFunctor.{0} AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)
private abbrev coordinate := sphereHomologyDiagonalIso (AddCommGrpCat.of ℤ) 1 one_ne_zero
private abbrev generator : H.obj T := coordinate.inv (1 : ℤ)

-- Integer coordinates are read on the actual induced map. The second circle carries
-- a nonzero class, even though this chart collapse forgets its entire contribution.
example : H.map right generator ≠ 0 ∧ ∀ k l : ℤ,
    coordinate.hom (H.map q (k • H.map left generator + l • H.map right generator)) = k := by
  let fold : X ⟶ T := TopCat.ofHom ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩
  have ret : right ≫ fold = 𝟙 T := by ext; rfl
  have idGen : coordinate.hom generator = (1 : ℤ) :=
    coordinate.addCommGroupIsoToAddEquiv.apply_symm_apply (1 : ℤ)
  have gen_ne : generator ≠ 0 := fun h => one_ne_zero (idGen.symm.trans
    ((congrArg coordinate.hom h).trans (map_zero coordinate.hom.hom)))
  have eval_id {A : TopCat.{0}} (j : T ⟶ A) (f : A ⟶ T) (h : j ≫ f = 𝟙 T) :
      H.map f (H.map j generator) = generator := by
    rw [← ConcreteCategory.comp_apply, ← H.map_comp, h, H.map_id]; rfl
  have kill : H.map q (H.map right generator) = 0 := by
    have hz := isZero_singularHomology_punit AddCommGrpCat (AddCommGrpCat.of ℤ) 1 one_ne_zero
    rw [← ConcreteCategory.comp_apply, ← H.map_comp, onRight, H.map_comp,
      hz.eq_zero_of_src (H.map pole), comp_zero]
    rfl
  constructor
  · intro h; apply gen_ne
    rw [← eval_id right fold ret, h]; exact map_zero (H.map fold).hom
  · intro k l
    change coordinate.hom.hom ((H.map q).hom (_ + _)) = k
    rw [map_add, map_zsmul, map_zsmul, eval_id left q onLeft, kill, smul_zero, add_zero,
      map_zsmul, idGen]; simp

-- A support with two distinct finite points. Globally the map kills a circle,
-- but its induced map relative to the complement of the two-point support is invertible.
private abbrev K : Set T :=
  {b ((0 : V) : OnePoint V), b ((EuclideanSpace.single 0 1 : V) : OnePoint V)}

example : K.ncard = 2 := by
  apply Set.ncard_pair
  intro h
  have eq := OnePoint.coe_injective (b.injective h)
  have hc := congrArg (fun v : V => v 0) eq
  simp at hc

example : IsIso ((relativeSingularHomologyFunctor.{0} AddCommGrpCat (AddCommGrpCat.of (ZMod 4)) 1)
    |>.map (supportedMap q K)) := by
  apply isIso_collapse
  · exact isClosed_singleton.union isClosed_singleton
  · rintro (h | h) <;> exact OnePoint.coe_ne_infty _ (b.injective h).symm

end ChartCollapseTest
