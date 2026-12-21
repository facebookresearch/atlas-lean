/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Canonical homology factors for opposite chosen homology data

These identities keep the native homology-of-opposite isomorphism between
the two canonical homology objects. Passing chosen left or right data
through op or unop changes neither the resulting normalized chart nor its
source. The proofs use the actual native comparison-map compositions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Returning chosen left data through unop and op preserves its homology chart. -/
lemma LeftHomologyData.unopOp_homologyIso {S : ShortComplex Cᵒᵖ} [S.HasHomology]
    (h : S.LeftHomologyData) : h.unop.op.homologyIso = h.homologyIso := by
  let γ : LeftHomologyMapData (𝟙 S) h.unop.op h :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := by simp [LeftHomologyData.unop, RightHomologyData.op]
      commf' := by simp only [RightHomologyData.op_f', LeftHomologyData.unop_g',
        Quiver.Hom.op_unop, id_τ₁, Category.id_comp, Category.comp_id]
      commπ := by simp [LeftHomologyData.unop, RightHomologyData.op] }
  have hh : h.leftHomologyIso.hom = h.unop.op.leftHomologyIso.hom := by
    simpa only [γ, leftHomologyMap_id, Category.id_comp, Category.comp_id] using
      γ.leftHomologyMap_comm
  apply Iso.ext
  change S.leftHomologyIso.inv ≫ h.unop.op.leftHomologyIso.hom =
    S.leftHomologyIso.inv ≫ h.leftHomologyIso.hom
  rw [hh]

/-- Returning chosen left data through op and unop preserves its homology chart. -/
lemma LeftHomologyData.opUnop_homologyIso {S : ShortComplex C} [S.HasHomology]
    (h : S.LeftHomologyData) : h.op.unop.homologyIso = h.homologyIso := by
  let γ : LeftHomologyMapData (𝟙 S) h.op.unop h :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := by simp [LeftHomologyData.op, RightHomologyData.unop]
      commf' := by simp only [RightHomologyData.unop_f', LeftHomologyData.op_g',
        Quiver.Hom.unop_op, id_τ₁, Category.id_comp, Category.comp_id]
      commπ := by simp [LeftHomologyData.op, RightHomologyData.unop] }
  have hh : h.leftHomologyIso.hom = h.op.unop.leftHomologyIso.hom := by
    simpa only [γ, leftHomologyMap_id, Category.id_comp, Category.comp_id] using
      γ.leftHomologyMap_comm
  apply Iso.ext
  change S.leftHomologyIso.inv ≫ h.op.unop.leftHomologyIso.hom =
    S.leftHomologyIso.inv ≫ h.leftHomologyIso.hom
  rw [hh]

/-- Right homology data transported through op retain the canonical native homology factor. -/
lemma RightHomologyData.op_homologyIso {S : ShortComplex C} [S.HasHomology]
    (h : S.RightHomologyData) :
    h.op.homologyIso = S.homologyOpIso ≪≫ h.homologyIso.symm.op := by
  have hh : h.op.leftHomologyIso.hom =
      S.leftHomologyOpIso.hom ≫ h.rightHomologyIso.inv.op := by
    let γ := rightHomologyMapData (𝟙 S) h S.rightHomologyData
    have hc := γ.op.leftHomologyMap_comm
    change leftHomologyMap (opMap (𝟙 S)) ≫ h.op.leftHomologyIso.hom =
      S.rightHomologyData.op.leftHomologyIso.hom ≫ γ.φH.op at hc
    rw [opMap_id, leftHomologyMap_id, Category.id_comp] at hc
    rw [← γ.rightHomologyMap'_eq] at hc
    exact hc
  apply Iso.ext
  apply (cancel_epi S.op.leftHomologyIso.hom).1
  dsimp only [LeftHomologyData.homologyIso, RightHomologyData.homologyIso,
    homologyOpIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.op_hom]
  simp only [op_comp, Category.assoc, Iso.hom_inv_id_assoc]
  change h.op.leftHomologyIso.hom = S.leftHomologyOpIso.hom ≫
    (S.rightHomologyIso.op).inv ≫ (S.rightHomologyIso.op).hom ≫
      (h.rightHomologyIso.op).inv
  rw [(S.rightHomologyIso.op).inv_hom_id_assoc]
  change h.op.leftHomologyIso.hom =
    S.leftHomologyOpIso.hom ≫ h.rightHomologyIso.inv.op
  exact hh

/-- The unop right chart of full homology data retains the native unop homology factor. -/
lemma HomologyData.unop_right_homologyIso {S : ShortComplex Cᵒᵖ} [S.HasHomology]
    (h : S.HomologyData) :
    h.unop.right.homologyIso =
      (S.unop.homologyOpIso).unop ≪≫ h.left.homologyIso.symm.unop := by
  have hop := (h.unop.right.op_homologyIso)
  have hu := congrArg Iso.unop hop
  change h.left.unop.op.homologyIso.unop =
    ((S.unop).homologyOpIso ≪≫ h.unop.right.homologyIso.symm.op).unop at hu
  rw [h.left.unopOp_homologyIso] at hu
  apply Iso.ext
  have hc : h.left.homologyIso.unop.hom =
      h.unop.right.homologyIso.inv ≫ (S.unop.homologyOpIso).unop.hom := by
    simpa only [Iso.trans_hom, Iso.trans_inv, Iso.op_hom, Iso.unop_hom,
      unop_comp, Iso.symm_inv, Iso.symm_hom, Quiver.Hom.unop_op] using congrArg Iso.hom hu
  apply (cancel_mono h.left.homologyIso.unop.hom).1
  calc
    h.unop.right.homologyIso.hom ≫ h.left.homologyIso.unop.hom =
        h.unop.right.homologyIso.hom ≫
          (h.unop.right.homologyIso.inv ≫ (S.unop.homologyOpIso).unop.hom) := by rw [hc]
    _ = (S.unop.homologyOpIso).unop.hom := by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = ((S.unop.homologyOpIso).unop.hom ≫ h.left.homologyIso.symm.unop.hom) ≫
        h.left.homologyIso.unop.hom := by
      simp only [Category.assoc, Iso.unop_symm, Iso.symm_hom,
        Iso.inv_hom_id, Category.comp_id]

/-- The unop left chart of full homology data retains the same native unop homology factor. -/
lemma HomologyData.unop_left_homologyIso {S : ShortComplex Cᵒᵖ} [S.HasHomology]
    (h : S.HomologyData) :
    h.unop.left.homologyIso =
      (S.unop.homologyOpIso).unop ≪≫ h.right.homologyIso.symm.unop := by
  rw [h.unop.left_homologyIso_eq_right_homologyIso_trans_iso_symm,
    h.unop_right_homologyIso, h.right_homologyIso_eq_left_homologyIso_trans_iso]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.unop_hom, unop_comp, Category.assoc, HomologyData.unop, Iso.unop_inv]

/-- The op/unop full-data formula calibrates a left chart against its actual opposite
right chart. -/
lemma HomologyData.op_unop_left_homologyIso {S : ShortComplex C} [S.HasHomology]
    (h : S.HomologyData) :
    h.left.homologyIso =
      (S.homologyOpIso).unop ≪≫ h.op.right.homologyIso.symm.unop := by
  have hu := h.op.unop_left_homologyIso
  change h.left.op.unop.homologyIso =
    (S.homologyOpIso).unop ≪≫ h.op.right.homologyIso.symm.unop at hu
  rw [h.left.opUnop_homologyIso] at hu
  exact hu

end CategoryTheory.ShortComplex
