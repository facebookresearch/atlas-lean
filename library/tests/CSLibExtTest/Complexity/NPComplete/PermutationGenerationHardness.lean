/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PermutationGenerationHardness
import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction

/-!
Tests for `CSLibExt.Complexity.NPComplete.PermutationGenerationHardness`:
1. Exact type check of `satDec_polyManyOneRed_permutationGeneration`.
2. Non-3-colorable complete graph `K₄` produces a well-formed, infeasible PERMUTATION GENERATION
   instance (the target of undecodable inputs under `reduceCol`).
3. Small 3-colorable single-edge graph `(2, [(0, 1)])` produces a well-formed, feasible
   PERMUTATION GENERATION instance.
4. Undecodable bitstring `[]` is mapped to a no-instance of `permutationGenerationDec` by the
   reduction witness of `satDec_polyManyOneRed_permutationGeneration`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Test

open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec permutationGenerationDec :=
  satDec_polyManyOneRed_permutationGeneration

private def k4Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

example : WellFormed (colInst 4 k4Edges) ∧ ¬ PermutationGenerationFeasible (colInst 4 k4Edges) := by
  have hb : ∀ e ∈ k4Edges, e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 := by decide
  refine ⟨colInst_wellFormed (by omega) (by decide) hb, ?_⟩
  rw [colInst_feasible_iff (by omega) (by decide) hb]
  rintro ⟨c, hc⟩
  have h01 : (c 0).val ≠ (c 1).val := fun h => hc (0, 1) (by decide) (Fin.ext h)
  have h02 : (c 0).val ≠ (c 2).val := fun h => hc (0, 2) (by decide) (Fin.ext h)
  have h03 : (c 0).val ≠ (c 3).val := fun h => hc (0, 3) (by decide) (Fin.ext h)
  have h12 : (c 1).val ≠ (c 2).val := fun h => hc (1, 2) (by decide) (Fin.ext h)
  have h13 : (c 1).val ≠ (c 3).val := fun h => hc (1, 3) (by decide) (Fin.ext h)
  have h23 : (c 2).val ≠ (c 3).val := fun h => hc (2, 3) (by decide) (Fin.ext h)
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  omega

example : WellFormed (colInst 2 [(0, 1)]) ∧ PermutationGenerationFeasible (colInst 2 [(0, 1)]) := by
  have hb : ∀ e ∈ ([(0, 1)] : List (ℕ × ℕ)), e.1 < 2 ∧ e.2 < 2 ∧ e.1 ≠ e.2 := by decide
  refine ⟨colInst_wellFormed (by omega) (by decide) hb, ?_⟩
  rw [colInst_feasible_iff (by omega) (by decide) hb]
  exact ⟨fun v => if v = 0 then 0 else 1, by decide⟩

example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    permutationGenerationDec (f []) = false := by
  obtain ⟨f, hf, heq⟩ := satDec_polyManyOneRed_permutationGeneration
  refine ⟨f, hf, ?_⟩
  rw [← heq []]
  simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, Cslib.CookLevin.IsSATEncoded,
    Cslib.CookLevin.encodeCNF]

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Test
