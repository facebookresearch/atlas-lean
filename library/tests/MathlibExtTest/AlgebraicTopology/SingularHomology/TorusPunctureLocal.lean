/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.TorusPunctureLocal
import Mathlib.Tactic

noncomputable section
open AlgebraicTopology CategoryTheory TorusWedge
local notation "T" => UnitAddCircle × UnitAddCircle

-- A prescribed local class at *any* point, even on a coordinate circle, has a unique
-- global lift by the actual absolute-to-relative map.
example (c : T) (v : localSingularHomology (AddCommGrpCat.of ℤ) 2 (TopCat.of T) c) :
    let P := TopPair.ofSubset (X := TopCat.of T) ({c}ᶜ : Set T)
    let f := singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ) P 2
    ∃! u, f u = v := by
  dsimp only
  let f := singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ)
    (TopPair.ofSubset (X := TopCat.of T) ({c}ᶜ : Set T)) 2
  have : IsIso f := torus_local_two c
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso f).surjective v
  exact ⟨u, hu, fun w hw ↦ (ConcreteCategory.bijective_of_isIso f).injective (hw.trans hu.symm)⟩

end
