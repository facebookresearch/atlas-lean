/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.JointKernelChart
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.ChartTransport

/-!
# Actual transport of the joint relation-kernel chart

The native joint relation map and common-pullback map commute with the
constructed joint-kernel chart. The signed second coordinate is preserved
by the same original middle component. Passing to the split chart gives
the actual triangular correction matrix, so the common refinement and
stable-kernel transport use one coherent original diagram.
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

/-- The original joint relation map commutes with the actual native pullback chart. -/
@[reassoc] lemma jointKernelPullbackIso_naturality :
    jointRelationMap α β hbase ≫ (jointKernelPullbackIso P' Q').hom =
      (jointKernelPullbackIso P Q).hom ≫ pullbackMap α β hbase := by
  apply pullback.hom_ext
  · simp only [Category.assoc, jointKernelPullbackIso_fst,
      jointKernelPullbackIso_fst_assoc, pullbackMap_fst,
      jointRelationMap_inclusion_assoc, biprod.map_fst]
  · simp only [Category.assoc, jointKernelPullbackIso_snd,
      jointKernelPullbackIso_snd_assoc, pullbackMap_snd,
      jointRelationMap_inclusion_assoc, biprod.map_snd,
      Preadditive.comp_neg, Preadditive.neg_comp]

/-- The original identity pair gives the identity joint relation-kernel map. -/
@[simp] lemma jointRelationMap_id :
    jointRelationMap (𝟙 (ShortComplex.kernelSequence P.f))
      (𝟙 (ShortComplex.kernelSequence Q.f)) rfl = 𝟙 (kernel (jointPresentation P Q).f) := by
  apply (cancel_mono (jointKernelPullbackIso P Q).hom).mp
  rw [jointKernelPullbackIso_naturality, pullbackMap_id,
    Category.comp_id, Category.id_comp]

variable (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f)
  (s' : P'.p ⟶ Q'.p) (hs' : s' ≫ Q'.f = P'.f)

/-- The joint syzygy chart has the same actual triangular transport as the common pullback. -/
@[reassoc] lemma jointKernelSplitIso_naturality :
    jointRelationMap α β hbase ≫ (jointKernelSplitIso P' Q' s' hs').hom =
      (jointKernelSplitIso P Q s hs).hom ≫
        chartTransport α β hbase s hs s' hs' := by
  dsimp only [jointKernelSplitIso, chartTransport]
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (pullbackChart P Q s hs).hom (pullbackChart P Q s hs).inv,
    Iso.hom_inv_id, Category.id_comp,
    ← Category.assoc (jointKernelPullbackIso P Q).hom (pullbackMap α β hbase),
    ← jointKernelPullbackIso_naturality, Category.assoc]

/-- The constructed correction matrix is the actual map of the joint kernel in its split chart. -/
@[reassoc] lemma jointKernelSplitIso_matrix_naturality :
    jointRelationMap α β hbase ≫ (jointKernelSplitIso P' Q' s' hs').hom =
      (jointKernelSplitIso P Q s hs).hom ≫
        chartTransportMatrix α β hbase s hs s' hs' := by
  rw [← chartTransport_eq_matrix]
  exact jointKernelSplitIso_naturality α β hbase s hs s' hs'

variable {Z : C} {P'' Q'' : ProjectivePresentation Z}
  (α' : ShortComplex.kernelSequence P'.f ⟶ ShortComplex.kernelSequence P''.f)
  (β' : ShortComplex.kernelSequence Q'.f ⟶ ShortComplex.kernelSequence Q''.f)
  (hbase' : α'.τ₃ = β'.τ₃)

/-- The actual joint relation-kernel maps compose through the native common-pullback maps. -/
@[reassoc] lemma jointRelationMap_comp :
    jointRelationMap α β hbase ≫ jointRelationMap α' β' hbase' =
      jointRelationMap (α ≫ α') (β ≫ β')
        (by simp only [ShortComplex.comp_τ₃]; rw [hbase, hbase']) := by
  apply (cancel_mono (jointKernelPullbackIso P'' Q'').hom).mp
  simp only [Category.assoc, jointKernelPullbackIso_naturality]
  rw [← Category.assoc (jointRelationMap α β hbase)
    (jointKernelPullbackIso P' Q').hom, jointKernelPullbackIso_naturality,
    Category.assoc, ← pullbackMap_comp]

end CategoryTheory.ProjectivePresentation.StableKernel
