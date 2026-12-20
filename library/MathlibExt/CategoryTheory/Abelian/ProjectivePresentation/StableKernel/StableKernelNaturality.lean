/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.StableKernelIso
public import
  MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.TransportComposition

/-!
# Naturality of the constructed stable kernel comparison

The native common-pullback map respects reversal of the two original
presentations. Each side of the stable comparison has its actual split
chart transport. Cancelling the intervening native charts proves their
comparison square. The resulting two triangular matrices include the
section correction terms, so no compatibility of the chosen lifts is
required as an additional premise.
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

/-- Native pullback mapping commutes with reversing the two actual presentation rows. -/
@[reassoc] lemma pullbackMap_symmetry :
    pullbackMap α β hbase ≫ (pullbackSymmetry P'.f Q'.f).hom =
      (pullbackSymmetry P.f Q.f).hom ≫ pullbackMap β α hbase.symm := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullbackSymmetry_hom_comp_fst,
      pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_snd_assoc, pullbackMap_fst,
      pullbackMap_snd, pullbackMap_fst_assoc, pullbackMap_snd_assoc]

variable (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f)
  (t : Q.p ⟶ P.p) (ht : t ≫ P.f = Q.f)
  (s' : P'.p ⟶ Q'.p) (hs' : s' ≫ Q'.f = P'.f)
  (t' : Q'.p ⟶ P'.p) (ht' : t' ≫ P'.f = Q'.f)

/-- Transport through the two reversed actual charts gives the first stable-side map. -/
def reverseChartTransport : kernel P.f ⊞ Q.p ⟶ kernel P'.f ⊞ Q'.p :=
  (reversePullbackChart P Q t ht).inv ≫ pullbackMap α β hbase ≫
    (reversePullbackChart P' Q' t' ht').hom

/-- Reversed transport is the original transport of the actual reversed row maps. -/
lemma reverseChartTransport_eq :
    reverseChartTransport α β hbase t ht t' ht' =
      chartTransport β α hbase.symm t ht t' ht' := by
  have h := congrArg (fun m : pullbackObject P Q ⟶ pullbackObject Q' P' =>
    (pullbackSymmetry P.f Q.f).inv ≫ m) (pullbackMap_symmetry α β hbase)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  dsimp only [reverseChartTransport, reversePullbackChart, chartTransport]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (fun m : pullbackObject Q P ⟶ pullbackObject Q' P' =>
      (pullbackChart Q P t ht).inv ≫ m ≫
        (pullbackChart Q' P' t' ht').hom) h

/-- Both stable-side transports intertwine the actual constructed comparison maps. -/
@[reassoc] lemma stableKernelIso_naturality :
    reverseChartTransport α β hbase t ht t' ht' ≫
        (stableKernelIso P' Q' s' hs' t' ht').hom =
      (stableKernelIso P Q s hs t ht).hom ≫
        chartTransport α β hbase s hs s' hs' := by
  dsimp only [reverseChartTransport, stableKernelIso, chartTransport]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (reversePullbackChart P' Q' t' ht').hom
      (reversePullbackChart P' Q' t' ht').inv,
    Iso.hom_inv_id, Category.id_comp,
    ← Category.assoc (pullbackChart P Q s hs).hom (pullbackChart P Q s hs).inv,
    Iso.hom_inv_id, Category.id_comp]

/-- The two actual triangular matrices satisfy the stable comparison square. -/
@[reassoc] lemma stableKernelIso_matrix_naturality :
    chartTransportMatrix β α hbase.symm t ht t' ht' ≫
        (stableKernelIso P' Q' s' hs' t' ht').hom =
      (stableKernelIso P Q s hs t ht).hom ≫
        chartTransportMatrix α β hbase s hs s' hs' := by
  rw [← chartTransport_eq_matrix, ← chartTransport_eq_matrix,
    ← reverseChartTransport_eq]
  exact stableKernelIso_naturality α β hbase s hs t ht s' hs' t' ht'

end CategoryTheory.ProjectivePresentation.StableKernel
