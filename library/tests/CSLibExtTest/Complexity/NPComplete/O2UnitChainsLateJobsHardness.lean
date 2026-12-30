/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsHardness
import CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to the two-machine unit open shop with chains -/

namespace CSLibExtTest.Complexity.NPComplete.O2UnitChainsLateJobsHardness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs

-- One polynomial-time map accepts a satisfiable formula and rejects an unsatisfiable formula and
-- every malformed input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o2UnitChainsLateJobsDec (f (encodeCNF [])) = true ∧
    o2UnitChainsLateJobsDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → o2UnitChainsLateJobsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o2UnitChainsLateJobs
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, satDec_of_decodeCNF_eq_none hx]

-- With membership in NP the problem is NP-complete.
example : Cslib.Complexity.NPComplete o2UnitChainsLateJobsDec :=
  ⟨o2UnitChainsLateJobs_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_o2UnitChainsLateJobs⟩

-- One vertex and no edge give three chains of two jobs, of which one chain may be late.
example : shop 1 0 (fun _ => (0, 0)) = ([2, 2, 2, 4, 4, 4], [(0, 3), (1, 4), (2, 5)], 2) := by
  decide

-- One edge gives three objects: at stage `0` its corners exchange their slots by color, and the
-- third and fourth levels reverse the order of the slots.
example : (List.range 4).map (fun p => (List.range 9).map fun r =>
    place 2 1 (fun q => [(0, 1)].getD q (0, 0)) p (r / 3) (r % 3)) =
      [[0, 0, 0, 1, 1, 1, 2, 2, 2], [0, 1, 2, 0, 1, 2, 0, 1, 2],
        [2, 2, 2, 1, 1, 1, 0, 0, 0], [2, 1, 0, 2, 1, 0, 2, 1, 0]] := by
  decide

private def triangle : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

-- The triangle gives a feasible instance, also when the bound on the number of edges is not sharp.
example (m : ℕ) (hm : 3 ≤ m) :
    O2UnitChainsLateJobsFeasible (shop 3 m fun q => triangle.getD q (0, 0)) :=
  (feasible_shop_list_iff hm (by decide)).mpr
    ⟨fun a => if a = 0 then 0 else if a = 1 then 1 else 2,
      by unfold Cslib.Complexity.Karp.ColProper; decide⟩

private def k4 : List (ℕ × ℕ) := triangle ++ [(0, 3), (1, 3), (2, 3)]

-- The complete graph on four vertices has no proper 3-coloring and gives an infeasible instance.
example : ¬ O2UnitChainsLateJobsFeasible (shop 4 6 fun q => k4.getD q (0, 0)) := by
  rw [feasible_shop_list_iff (by decide) (by decide)]
  rintro ⟨col, h⟩
  have key : ∀ a b c d : Fin 3,
      ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d) := by decide
  exact key (col 0) (col 1) (col 2) (col 3) ⟨h (0, 1) (by decide), h (0, 2) (by decide),
    h (1, 2) (by decide), h (0, 3) (by decide), h (1, 3) (by decide), h (2, 3) (by decide)⟩

end CSLibExtTest.Complexity.NPComplete.O2UnitChainsLateJobsHardness
