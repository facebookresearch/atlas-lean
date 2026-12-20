/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.PullbackMaps
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.SplitCharts

/-!
# The actual triangular transport of split pullback charts

A pair of actual presentation-row morphisms maps the common pullback.
Transport through its two split charts has the original relation map and
first middle component on the diagonal. The off-diagonal term is the
kernel lift of the difference between the two transported sections.
This term is constructed from the original commuting squares; equality
of chosen projective lifts is not an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} {P Q : ProjectivePresentation X} {P' Q' : ProjectivePresentation Y}
  (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
  (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
  (hbase : α.τ₃ = β.τ₃)
  (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f)
  (s' : P'.p ⟶ Q'.p) (hs' : s' ≫ Q'.f = P'.f)

include hbase hs hs' in
/-- The actual difference of transported lift sections lies in the target relation kernel. -/
lemma sectionDifference_comp_zero : (s ≫ β.τ₂ - α.τ₂ ≫ s') ≫ Q'.f = 0 := by
  have hβ : (s ≫ β.τ₂) ≫ Q'.f = P.f ≫ α.τ₃ := by
    calc
      _ = s ≫ (Q.f ≫ β.τ₃) := by rw [Category.assoc, ← β.comm₂₃]
      _ = (s ≫ Q.f) ≫ β.τ₃ := (Category.assoc _ _ _).symm
      _ = _ := by rw [hs, ← hbase]
  have hα : (α.τ₂ ≫ s') ≫ Q'.f = P.f ≫ α.τ₃ := by
    rw [Category.assoc, hs', ← α.comm₂₃]
  rw [Preadditive.sub_comp, hβ, hα, sub_self]

/-- Native kernel lifting constructs the genuine off-diagonal chart correction. -/
def sectionCorrection : P.p ⟶ kernel Q'.f :=
  kernel.lift Q'.f (s ≫ β.τ₂ - α.τ₂ ≫ s')
    (sectionDifference_comp_zero α β hbase s hs s' hs')

/-- The correction retains the exact difference of original middle components and lifts. -/
@[reassoc (attr := simp)] lemma sectionCorrection_inclusion :
    sectionCorrection α β hbase s hs s' hs' ≫ kernel.ι Q'.f =
      s ≫ β.τ₂ - α.τ₂ ≫ s' := kernel.lift_ι _ _ _

/-- Native pullback mapping transported through the two actual split charts. -/
def chartTransport : kernel Q.f ⊞ P.p ⟶ kernel Q'.f ⊞ P'.p :=
  (pullbackChart P Q s hs).inv ≫ pullbackMap α β hbase ≫
    (pullbackChart P' Q' s' hs').hom

/-- Its projective coordinate is the original first presentation-object map. -/
@[reassoc (attr := simp)] lemma chartTransport_snd :
    chartTransport α β hbase s hs s' hs' ≫ biprod.snd = biprod.snd ≫ α.τ₂ := by
  dsimp only [chartTransport]
  simp only [Category.assoc, pullbackChart_hom_snd, pullbackMap_fst]
  rw [← Category.assoc, pullbackChart_inv_fst]

/-- The transported kernel summand is the original second relation map. -/
@[reassoc (attr := simp)] lemma chartTransport_inl :
    biprod.inl ≫ chartTransport α β hbase s hs s' hs' = β.τ₁ ≫ biprod.inl := by
  have h := (pullbackRowMap α β hbase).comm₁₂.symm
  change (pullbackRow P Q).f ≫ pullbackMap α β hbase =
    β.τ₁ ≫ (pullbackRow P' Q').f at h
  change biprod.inl ≫ (pullbackChart P Q s hs).inv ≫
    pullbackMap α β hbase ≫ (pullbackChart P' Q' s' hs').hom = _
  rw [← Category.assoc, pullbackChart_inl_inv, ← Category.assoc, h,
    Category.assoc, pullbackRow_f_chart]

/-- The projective summand has the actual first middle component as its lower coordinate. -/
@[reassoc (attr := simp)] lemma chartTransport_inr_snd :
    biprod.inr ≫ chartTransport α β hbase s hs s' hs' ≫ biprod.snd = α.τ₂ := by
  rw [Category.assoc, chartTransport_snd, ← Category.assoc, biprod.inr_snd,
    Category.id_comp]

/-- The upper projective-summand coordinate is the constructed section correction. -/
@[reassoc (attr := simp)] lemma chartTransport_inr_fst :
    biprod.inr ≫ chartTransport α β hbase s hs s' hs' ≫ biprod.fst =
      sectionCorrection α β hbase s hs s' hs' := by
  apply (cancel_mono (kernel.ι Q'.f)).mp
  change biprod.inr ≫ (pullbackChart P Q s hs).inv ≫ pullbackMap α β hbase ≫
    (pullbackChart P' Q' s' hs').hom ≫ biprod.fst ≫ kernel.ι Q'.f = _
  rw [← Category.assoc biprod.inr (pullbackChart P Q s hs).inv,
    pullbackChart_inr_inv]
  calc
    _ = pullbackSection P Q s hs ≫ pullbackMap α β hbase ≫
        (pullback.snd P'.f Q'.f - pullback.fst P'.f Q'.f ≫ s') := by
      rw [pullbackChart_hom_fst_inclusion]
    _ = pullbackSection P Q s hs ≫ pullback.snd P.f Q.f ≫ β.τ₂ -
        pullbackSection P Q s hs ≫ pullback.fst P.f Q.f ≫ α.τ₂ ≫ s' := by
      simp only [Preadditive.comp_sub, Category.assoc, pullbackMap_snd,
        pullbackMap_fst_assoc]
    _ = s ≫ β.τ₂ - α.τ₂ ≫ s' := by
      rw [← Category.assoc (pullbackSection P Q s hs) (pullback.snd P.f Q.f),
        pullbackSection_snd,
        ← Category.assoc (pullbackSection P Q s hs) (pullback.fst P.f Q.f),
        pullbackSection_fst, Category.id_comp]
    _ = _ := (sectionCorrection_inclusion α β hbase s hs s' hs').symm

/-- The actual triangular matrix retains both native diagonal maps and the correction. -/
def chartTransportMatrix : kernel Q.f ⊞ P.p ⟶ kernel Q'.f ⊞ P'.p :=
  biprod.desc (biprod.lift β.τ₁ 0)
    (biprod.lift (sectionCorrection α β hbase s hs s' hs') α.τ₂)

/-- The first matrix column is exactly the native original relation map. -/
@[reassoc (attr := simp)] lemma chartTransportMatrix_inl :
    biprod.inl ≫ chartTransportMatrix α β hbase s hs s' hs' = β.τ₁ ≫ biprod.inl := by
  simp only [chartTransportMatrix, biprod.inl_desc]
  apply biprod.hom_ext <;>
    simp only [biprod.lift_fst, biprod.lift_snd, Category.assoc,
      biprod.inl_fst, biprod.inl_snd, Category.comp_id, comp_zero]

/-- The second matrix column exposes the native correction and first middle map. -/
@[reassoc (attr := simp)] lemma chartTransportMatrix_inr :
    biprod.inr ≫ chartTransportMatrix α β hbase s hs s' hs' =
      biprod.lift (sectionCorrection α β hbase s hs s' hs') α.τ₂ :=
  biprod.inr_desc _ _

/-- The native transported morphism is the constructed triangular matrix. -/
lemma chartTransport_eq_matrix :
    chartTransport α β hbase s hs s' hs' =
      chartTransportMatrix α β hbase s hs s' hs' := by
  apply biprod.hom_ext'
  · rw [chartTransport_inl, chartTransportMatrix_inl]
  · rw [chartTransportMatrix_inr]
    apply biprod.hom_ext <;>
      simp only [Category.assoc, chartTransport_inr_fst, chartTransport_inr_snd,
        biprod.lift_fst, biprod.lift_snd]

end CategoryTheory.ProjectivePresentation.StableKernel
