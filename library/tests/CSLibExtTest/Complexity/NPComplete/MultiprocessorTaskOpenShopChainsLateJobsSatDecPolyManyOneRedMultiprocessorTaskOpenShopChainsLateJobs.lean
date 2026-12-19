/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsSatDecPolyManyOneRedMultiprocessorTaskOpenShopChainsLateJobs

/-!
# Tests for `satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsLateJobs`

The reduction from SAT to `OMPT2|chains; p_ij = 1|ΣU_i` is polynomial-time, sends a satisfiable
formula to a yes-instance, sends an unsatisfiable formula to a no-instance, and sends an
undecodable bit string to a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsSatDecPolyManyOneRedMultiprocessorTaskOpenShopChainsLateJobs

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

/-- `(x₀ ∨ ¬x₁) ∧ x₁`, satisfied by setting both variables to true. -/
private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

/-- `x₀ ∧ ¬x₀`, which no assignment satisfies. -/
private def contradictory : CNF := [[(0, true)], [(0, false)]]

private theorem satisfiable_sat : satDec (encodeCNF satisfiable) = true := by
  apply (satDec_encodeCNF _).mpr
  use fun _ => true
  intro C hC
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp⟩
  · exact ⟨1, true, by simp⟩

private theorem contradictory_unsat : satDec (encodeCNF contradictory) = false := by
  apply Bool.eq_false_iff.mpr
  intro hsat
  obtain ⟨a, ha⟩ := (satDec_encodeCNF _).mp hsat
  have ht := ha [(0, true)] (by simp [contradictory])
  have hf := ha [(0, false)] (by simp [contradictory])
  simp at ht hf
  simp [ht] at hf

/-- The reduction is polynomial-time and maps the three sample inputs to the right answers. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiprocessorTaskOpenShopChainsLateJobsDec (f (encodeCNF satisfiable)) = true ∧
    multiprocessorTaskOpenShopChainsLateJobsDec (f (encodeCNF contradictory)) = false ∧
    multiprocessorTaskOpenShopChainsLateJobsDec (f [true]) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsLateJobs
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← hcorrect]
  · exact satisfiable_sat
  · exact contradictory_unsat
  · exact satDec_of_decodeCNF_eq_none rfl

/-- Some bit string is a yes-instance of `OMPT2|chains; p_ij = 1|ΣU_i`. -/
example : ∃ x, multiprocessorTaskOpenShopChainsLateJobsDec x = true := by
  obtain ⟨f, -, hcorrect⟩ := satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsLateJobs
  exact ⟨f (encodeCNF satisfiable), (hcorrect _).symm.trans satisfiable_sat⟩

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsSatDecPolyManyOneRedMultiprocessorTaskOpenShopChainsLateJobs
