/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricPDCrystallineSheavesCrystallineStructureDescent

/-!
# Tests for crystalline structure descent
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.GeometricPDCrystallineTests
open MathlibExt.AlgebraicGeometry.GeometricPDCrystallineSheaves
open WantedExt.AlgebraicGeometry.GeometricPDCrystallineSheaves

variable (p : ℕ) [Fact p.Prime] (A : PDBase) (S : Over A.reduction)

example (P : Obj p A S) :
    IsIso ((CategoryTheory.toSheafify (topology p A S)
      (structureRingPresheaf p A S)).app (Opposite.op P)) := by
  have := CategoryTheory.isIso_toSheafify _ (crystalline_structure_descent p A S)
  infer_instance

example {ι : Type} (P : Obj p A S) (V : ι → Obj p A S) (f : ∀ i, V i ⟶ P)
    (hf : IsCover p A S P V f)
    (x : Presieve.FamilyOfElements (structureRingPresheaf p A S ⋙ forget CommRingCat.{1})
      (Presieve.ofArrows V f)) (hx : x.Compatible) :
    ∃! r : ULift.{1} P.ring, x.IsAmalgamation r := by
  have h := crystalline_structure_descent p A S
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _), isSheaf_iff_isSheaf_of_type] at h
  exact ((Presieve.isSheafFor_iff_generate _).mpr (h _ (cover_mem p A S P V f hf))) x hx
