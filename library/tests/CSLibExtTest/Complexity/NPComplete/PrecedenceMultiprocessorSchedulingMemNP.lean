/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING NP membership tests

The tests take two instances. Three jobs of durations `2`, `1` and `1`, the third after each of the
others, on two machines with deadline `3`, form a yes-instance: the first two jobs run side by side
from `0`, and the third runs from `2` on the machine of the first. Two jobs of duration `0` that
must each precede the other, on one machine with deadline `0`, are not well formed, although both
jobs can start at `0`; so they form a no-instance. The decision problem accepts the first instance,
also when its number of machines is written in another way, and rejects the second. The last test
states the membership in NP of the decision problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode delimit
  undelimit_delimit)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

private theorem fork_accepted : precedenceMultiprocessorSchedulingDec
    (bitEncode (([2, 1, 1], [(0, 2), (1, 2)], 2, 3) :
      PrecedenceMultiprocessorSchedulingInstance)) = true := by
  simp only [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun p hp => ?_, [0, 0, 2], rfl, [0, 1, 0], rfl, by decide, by decide, by decide,
    by decide⟩
  have h : ∃ ord : List ℕ, ord.Perm (List.range 3) ∧
      ∀ p ∈ [(0, 2), (1, 2)], ord.idxOf p.1 < ord.idxOf p.2 := ⟨[0, 1, 2], by decide, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, by decide, h⟩
  · exact ⟨by decide, by decide, by decide, h⟩

-- Both jobs start at `0` on the one machine, but no order puts each job before the other.
private theorem cycle_feasible_not_wellFormed :
    PrecedenceMultiprocessorSchedulingFeasible
        (([0, 0], [(0, 1), (1, 0)], 1, 0) : PrecedenceMultiprocessorSchedulingInstance) ∧
      ¬ WellFormed (([0, 0], [(0, 1), (1, 0)], 1, 0) :
        PrecedenceMultiprocessorSchedulingInstance) := by
  refine ⟨⟨[0, 0], rfl, [0, 0], rfl, by decide, by decide, by decide, by decide⟩, fun h => ?_⟩
  obtain ⟨-, -, -, ord, -, hord⟩ := h (0, 1) (by simp)
  have h₁ := hord (0, 1) (by simp)
  have h₂ := hord (1, 0) (by simp)
  dsimp only at h₁ h₂
  omega

private theorem cycle_rejected : precedenceMultiprocessorSchedulingDec
    (bitEncode (([0, 0], [(0, 1), (1, 0)], 1, 0) :
      PrecedenceMultiprocessorSchedulingInstance)) = false := by
  simp only [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => cycle_feasible_not_wellFormed.2 h.1

-- The number of machines `2`, written as the bit `false` rather than as its canonical code
-- `false, true`.
private abbrev forkTwoWays : List Bool :=
  delimit (bitEncode ([2, 1, 1] : List ℕ)) ++
    (delimit (bitEncode ([(0, 2), (1, 2)] : List (ℕ × ℕ))) ++
      (delimit [false] ++ bitEncode (3 : ℕ)))

/-- The yes-instance with the number of machines written in another way decodes to the same
instance, so it is accepted too. -/
example : precedenceMultiprocessorSchedulingDec forkTwoWays = true := by
  have h : bitDecode (α := PrecedenceMultiprocessorSchedulingInstance) forkTwoWays =
      some ([2, 1, 1], [(0, 2), (1, 2)], 2, 3) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, bitDecode_bitEncode, Option.map_some]
    rfl
  have hacc := fork_accepted
  simp only [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode] at hacc
  simp only [precedenceMultiprocessorSchedulingDec, h]
  exact hacc

/-- PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING belongs to NP. -/
example : precedenceMultiprocessorSchedulingDec ∈ Cslib.Complexity.NP :=
  precedenceMultiprocessorScheduling_mem_NP

end CSLibExtTest.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingMemNP
