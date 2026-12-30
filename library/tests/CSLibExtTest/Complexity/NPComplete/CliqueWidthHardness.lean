/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.Encoding
import CSLibExt.Complexity.NPComplete.CliqueWidthHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to CLIQUE-WIDTH
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueWidthHardness

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.CliqueWidth
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Internal (build build_feasible_iff)

-- The answer is yes for `x₀`, and no for `x₀ ∧ ¬ x₀` and for a bit string that is not a formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    cliqueWidthDec (f (encodeCNF [[(0, true)]])) = true ∧
    cliqueWidthDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    cliqueWidthDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cliqueWidth
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

-- One pair and one copy give five vertices in the two cliques, all adjacent. Each has a center and
-- fifteen leaves, and each of the ten edges between them gives three edges between leaves.
example : (build [0] [] [0] [(0, 0)] 0).1 = 80 ∧
    (build [0] [] [0] [(0, 0)] 0).2.1.length = 105 := by
  decide +kernel

-- Two of three vertices are related, so the answer for the clique size two is yes.
example : CliqueWidthFeasible (build (List.range 3) (List.range 12) (List.range 16)
    [(0, 0), (1, 1), (2, 2), (0, 1), (1, 0)] 79) :=
  (build_feasible_iff (n := 3) (a := 12) (k := 2) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)).mpr ⟨{0, 1}, by decide, by decide⟩

-- Without that edge there is no pair of related vertices.
example : ¬ CliqueWidthFeasible (build (List.range 3) (List.range 12) (List.range 16)
    [(0, 0), (1, 1), (2, 2)] 71) := fun h => by
  have := (build_feasible_iff (n := 3) (a := 12) (k := 2) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp h
  revert this
  decide

end CSLibExtTest.Complexity.NPComplete.CliqueWidthHardness
