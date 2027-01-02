/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KPlumberHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-! # The KPLUMBER reduction and its consequence for hardness -/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

open Cslib.Complexity.Karp

-- The board of a triangle has a solution, from three different colors.
example : KPlumberFeasible (grid 9 (constraints 9 [(0, 1), (0, 2), (1, 2)])) := by
  rw [feasible_grid (proper_constraints (by decide)), exists_holds_iff (by decide)]
  exact ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, by simp [ColProper]⟩

-- The board of a complete graph on four vertices has none.
example : ¬KPlumberFeasible
    (grid 12 (constraints 12 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) := by
  rw [feasible_grid (proper_constraints (by decide)), exists_holds_iff (by decide)]
  rintro ⟨f, hf⟩
  simp only [ColProper, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at hf
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d at hf
  revert a b c d
  decide

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec kPlumberDec :=
  satDec_polyManyOneRed_kPlumber

example : Cslib.Complexity.NPHard kPlumberDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_kPlumber

end MetaMathlibExt.Complexity.NPComplete.KPlumber
