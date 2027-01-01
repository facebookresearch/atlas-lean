/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KingdominoHardness
import CSLibExt.Complexity.NPComplete.Kingdomino.Compile
import CSLibExt.Complexity.NPComplete.Kingdomino.Sound
import CSLibExt.Complexity.NPComplete.Kingdomino.Complete

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- The exact target type has no well-formedness hypothesis on the input word. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec kingdominoDec :=
  satDec_polyManyOneRed_kingdomino

/-- Padding with an isolated vertex preserves the positive triangle instance. -/
example : KingdominoFeasible (instanceOf 4 [(0, 1), (1, 2), (2, 0)]) := by
  apply feasible_of_coloring (fun i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩)
  decide

/-- Four pairwise adjacent vertices cannot collect every prize. -/
example : ¬KingdominoFeasible (instanceOf 4
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  intro h
  obtain ⟨f, hf⟩ := coloring_of_feasible (by decide) h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const] at hf
  omega
