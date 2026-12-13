/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.FiniteStageSubgroups
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.Data.ZMod.Basic

/-! # A relation that first holds at a later stage -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Function HomologicalComplex

namespace FiniteStageTest

private abbrev R := ZMod 4
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev M := AddCommGrpCat.of R
private abbrev arrow : Z ⟶ M := AddCommGrpCat.ofHom (Int.castAddHom R)
private abbrev D := ComposableArrows.mk₁ arrow ⋙ single AddCommGrpCat (.down ℕ) 1
private abbrev HH := (homologyFunctor AddCommGrpCat (.down ℕ) 1)

private def terminalIso : (colimit D).homology 1 ≅ M :=
  HH.mapIso (colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal (Fin.isTerminalLast 1) D⟩) ≪≫
    singleObjHomologySelfIso (.down ℕ) 1 M

private abbrev B := (⊤ : AddSubgroup ((colimit D).homology 1))
private abbrev unitClass : B := ⟨terminalIso.inv (1 : R), by trivial⟩

private lemma unit_ne : unitClass ≠ 0 := by
  intro h
  have := congrArg (fun z : B => terminalIso.hom z.val) h
  have he := terminalIso.addCommGroupIsoToAddEquiv.apply_symm_apply (1 : R)
  exact (by decide : (1 : R) ≠ 0) (he.symm.trans (this.trans (map_zero terminalIso.hom.hom)))

private lemma four_unit : (4 : ℕ) • unitClass = 0 := by
  apply Subtype.ext
  change (4 : ℕ) • terminalIso.inv.hom (1 : R) = 0
  rw [← map_nsmul, show (4 : ℕ) • (1 : R) = 0 by decide, map_zero]

private lemma no_early_embedding (s : B →+ (D.obj 0).homology 1) (hs : Injective s) : False := by
  let e := (singleObjHomologySelfIso (.down ℕ) 1 Z).addCommGroupIsoToAddEquiv
  let t := e.toAddMonoidHom.comp s
  have hz : (4 : ℕ) • t unitClass = 0 := by rw [← map_nsmul, four_unit, map_zero]
  have he : t unitClass = 0 := (nsmul_eq_zero_iff_right (by decide : (4 : ℕ) ≠ 0)).mp hz
  exact unit_ne (hs (e.injective (he.trans (map_zero t).symm)))

-- Individually all residue classes lift to the first stage, but the order-four generator
-- cannot be lifted there with its relation. Every subgroup realization must use stage one.
example : Surjective (homologyMap (D.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) 1) ∧
    ∃ (j : Fin 2) (s : B →+ (D.obj j).homology 1), j = 1 ∧ Injective s ∧
      (homologyMap (colimit.ι D j) 1).hom.comp s = B.subtype := by
  constructor
  · let e := singleObjHomologySelfIso (.down ℕ) 1 M
    let b := singleObjHomologySelfIso (.down ℕ) 1 Z
    intro y
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := 4) (e.hom y)
    refine ⟨b.inv z, e.addCommGroupIsoToAddEquiv.injective ?_⟩
    have eq := ConcreteCategory.congr_hom
      (singleObjHomologySelfIso_hom_naturality (.down ℕ) 1 arrow) (b.inv z)
    exact eq.trans ((congrArg arrow (b.addCommGroupIsoToAddEquiv.apply_symm_apply z)).trans hz)
  · have : Finite ((colimit D).homology 1) := Finite.of_injective _
      terminalIso.addCommGroupIsoToAddEquiv.injective
    have hB : B.FG := (AddGroup.fg_iff_addSubgroup_fg B).mp inferInstance
    obtain ⟨j, s, hs, h⟩ := exists_stage_homology_subgroup D (colimit.isColimit D) 1 B hB
    exact ⟨j, s, by
      fin_cases j
      · exact (no_early_embedding s hs).elim
      · rfl, hs, h⟩

end FiniteStageTest
