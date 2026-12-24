/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-! Cycle and opcycle characteristics of the homology isomorphism in the opposite category. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (S : ShortComplex C) [S.HasHomology]

/-- Opposite homology carries the cycle quotient to the opposite homology inclusion. -/
@[reassoc] lemma homologyOpIso_homologyπ_character :
    S.op.homologyπ ≫ S.homologyOpIso.hom =
      S.cyclesOpIso.hom ≫ S.homologyι.op := by
  simp only [homologyOpIso, Iso.trans_hom, Iso.symm_hom, Iso.op_hom]
  conv_lhs => arg 2; rw [← Category.assoc]
  let h : S.op.LeftHomologyData := S.rightHomologyData.op
  let E : h.H ≅ Opposite.op S.homology := S.rightHomologyIso.symm.op
  have hp : S.op.homologyπ ≫ h.homologyIso.hom = h.cyclesIso.hom ≫ h.π :=
    h.homologyπ_comp_homologyIso_hom
  have hi : h.π ≫ E.hom = S.homologyι.op :=
    (op_comp (f := S.rightHomologyIso.inv) (g := S.rightHomologyι)).symm
  change S.op.homologyπ ≫ (h.homologyIso.hom ≫ E.hom) =
    h.cyclesIso.hom ≫ S.homologyι.op
  exact (Category.assoc S.op.homologyπ h.homologyIso.hom E.hom).symm.trans
    ((congrArg (fun z : S.op.cycles ⟶ h.H => z ≫ E.hom) hp).trans
      ((Category.assoc h.cyclesIso.hom h.π E.hom).trans
        (congrArg (fun z : h.K ⟶ Opposite.op S.homology => h.cyclesIso.hom ≫ z) hi)))

/-- The opposite homology inclusion corresponds to the opposite cycle quotient. -/
@[reassoc] lemma homologyOpIso_homologyι_character :
    S.op.homologyι ≫ S.opcyclesOpIso.hom =
      S.homologyOpIso.hom ≫ S.homologyπ.op := by
  apply (cancel_epi S.op.homologyπ).1
  calc
    S.op.homologyπ ≫ (S.op.homologyι ≫ S.opcyclesOpIso.hom) =
        S.op.iCycles ≫ S.iCycles.op := by
      rw [← Category.assoc, S.op.homology_π_ι, Category.assoc,
        op_pOpcycles_opcyclesOpIso_hom]
    _ = (S.cyclesOpIso.hom ≫ S.pOpcycles.op) ≫ S.iCycles.op := by
      rw [← cyclesOpIso_inv_op_iCycles, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp]
    _ = S.cyclesOpIso.hom ≫ (S.iCycles ≫ S.pOpcycles).op := by
      rw [op_comp, Category.assoc]
    _ = S.cyclesOpIso.hom ≫ (S.homologyπ ≫ S.homologyι).op := by
      rw [S.homology_π_ι]
    _ = (S.op.homologyπ ≫ S.homologyOpIso.hom) ≫ S.homologyπ.op := by
      rw [homologyOpIso_homologyπ_character, Category.assoc, op_comp]
    _ = S.op.homologyπ ≫ (S.homologyOpIso.hom ≫ S.homologyπ.op) := Category.assoc _ _ _

end CategoryTheory.ShortComplex
