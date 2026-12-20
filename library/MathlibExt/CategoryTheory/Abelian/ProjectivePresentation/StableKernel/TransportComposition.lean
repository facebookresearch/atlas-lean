/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.ChartTransport
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.Abel

/-!
# Coherence of actual stable-chart transport

Transport is defined through the actual native common-pullback map, so
identity and composition follow by cancellation of the intervening split
chart. The constructed triangular matrices inherit those same laws.
The off-diagonal correction satisfies its explicit crossed composition
equation on original presentation-row morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C} {P Q : ProjectivePresentation X}
  {P' Q' : ProjectivePresentation Y} {P'' Q'' : ProjectivePresentation Z}

/-- The native identity pullback map transports to the actual identity split-chart map. -/
@[simp] lemma chartTransport_id (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f) :
    chartTransport (𝟙 (ShortComplex.kernelSequence P.f))
      (𝟙 (ShortComplex.kernelSequence Q.f)) rfl s hs s hs = 𝟙 _ := by
  simp only [chartTransport, pullbackMap_id, Category.id_comp, Iso.inv_hom_id]

variable
  (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
  (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
  (hbase : α.τ₃ = β.τ₃)
  (α' : ShortComplex.kernelSequence P'.f ⟶ ShortComplex.kernelSequence P''.f)
  (β' : ShortComplex.kernelSequence Q'.f ⟶ ShortComplex.kernelSequence Q''.f)
  (hbase' : α'.τ₃ = β'.τ₃)
  (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f)
  (s' : P'.p ⟶ Q'.p) (hs' : s' ≫ Q'.f = P'.f)
  (s'' : P''.p ⟶ Q''.p) (hs'' : s'' ≫ Q''.f = P''.f)

/-- Actual chart transport composes through the native pullback-map composition. -/
@[reassoc] lemma chartTransport_comp :
    chartTransport α β hbase s hs s' hs' ≫
        chartTransport α' β' hbase' s' hs' s'' hs'' =
      chartTransport (α ≫ α') (β ≫ β')
        (by simp only [ShortComplex.comp_τ₃]; rw [hbase, hbase']) s hs s'' hs'' := by
  dsimp only [chartTransport]
  simp only [Category.assoc]
  rw [← Category.assoc (pullbackChart P' Q' s' hs').hom
      (pullbackChart P' Q' s' hs').inv,
    Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc (pullbackMap α β hbase) (pullbackMap α' β' hbase'),
    ← pullbackMap_comp]

/-- The constructed triangular matrices compose by the same actual chart transport. -/
@[reassoc] lemma chartTransportMatrix_comp :
    chartTransportMatrix α β hbase s hs s' hs' ≫
        chartTransportMatrix α' β' hbase' s' hs' s'' hs'' =
      chartTransportMatrix (α ≫ α') (β ≫ β')
        (by simp only [ShortComplex.comp_τ₃]; rw [hbase, hbase']) s hs s'' hs'' := by
  rw [← chartTransport_eq_matrix, ← chartTransport_eq_matrix,
    ← chartTransport_eq_matrix, chartTransport_comp]

/-- The correction is zero for an identity row map with the same original lift. -/
@[simp] lemma sectionCorrection_id :
    sectionCorrection (𝟙 (ShortComplex.kernelSequence P.f))
      (𝟙 (ShortComplex.kernelSequence Q.f)) rfl s hs s hs = 0 := by
  apply (cancel_mono (kernel.ι Q.f)).mp
  simp only [sectionCorrection_inclusion, ShortComplex.id_τ₂,
    Category.comp_id, Category.id_comp, sub_self, zero_comp]

/-- The off-diagonal term satisfies the actual crossed composition law. -/
lemma sectionCorrection_comp :
    sectionCorrection (α ≫ α') (β ≫ β')
        (by simp only [ShortComplex.comp_τ₃]; rw [hbase, hbase']) s hs s'' hs'' =
      sectionCorrection α β hbase s hs s' hs' ≫ β'.τ₁ +
        α.τ₂ ≫ sectionCorrection α' β' hbase' s' hs' s'' hs'' := by
  apply (cancel_mono (kernel.ι Q''.f)).mp
  simp only [Preadditive.add_comp, Category.assoc, sectionCorrection_inclusion,
    ShortComplex.comp_τ₂]
  rw [β'.comm₁₂]
  rw [← Category.assoc (sectionCorrection α β hbase s hs s' hs') (kernel.ι Q'.f),
    sectionCorrection_inclusion]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  abel

/-- Identity triangular transport has no off-diagonal comparison error. -/
@[simp] lemma chartTransportMatrix_id :
    chartTransportMatrix (𝟙 (ShortComplex.kernelSequence P.f))
      (𝟙 (ShortComplex.kernelSequence Q.f)) rfl s hs s hs = 𝟙 _ := by
  rw [← chartTransport_eq_matrix, chartTransport_id]

end CategoryTheory.ProjectivePresentation.StableKernel
