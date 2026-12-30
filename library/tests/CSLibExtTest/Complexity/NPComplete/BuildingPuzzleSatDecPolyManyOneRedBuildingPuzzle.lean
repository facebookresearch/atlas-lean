/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BuildingPuzzleSatDecPolyManyOneRedBuildingPuzzle

/-!
# Tests for the SAT reduction to the Building puzzle

One polynomial-time reduction handles a satisfiable formula, a contradictory formula, and
a malformed encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.BuildingPuzzleSatDecPolyManyOneRedBuildingPuzzle

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      buildingPuzzleDec (f (encodeCNF [[(0, true)]])) = true ∧
      buildingPuzzleDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      buildingPuzzleDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_buildingPuzzle
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    have hs : IsSATEncoded (encodeCNF [[(0, true)]]) :=
      ⟨_, rfl, fun _ => true, by simp⟩
    simp [satDec, SATLang, hs]
  · rw [← h]
    have hn : ¬ IsSATEncoded (encodeCNF [[(0, true)], [(0, false)]]) := by
      rintro ⟨φ, hφ, v, hv⟩
      have hform := encodeCNF_injective hφ
      subst φ
      have hp := hv [(0, true)] (by simp)
      have hm := hv [(0, false)] (by simp)
      simp at hp hm
      exact Bool.noConfusion (hp.symm.trans hm)
    simp [satDec, SATLang, hn]

  · rw [← h]
    have hn : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, hφ, _⟩
      have he : decodeCNF [true] = some φ := (decodeCNF_eq_some_iff _ _).2 hφ.symm
      contradiction
    simp [satDec, SATLang, hn]

end CSLibExtTest.Complexity.NPComplete.BuildingPuzzleSatDecPolyManyOneRedBuildingPuzzle
