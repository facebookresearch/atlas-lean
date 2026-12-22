/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HittingSetMemNP

/-!
# HITTING SET membership: noncanonical inputs

The same verifier must accept a singleton with a noncanonical payload and reject the row
that repeats that element using two different payloads.
-/

namespace CSLibExtTest.Complexity.NPComplete.HittingSetMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.HittingSet

example : hittingSetDec ∈ Cslib.Complexity.NP := hittingSet_mem_NP

-- Universe of size three, one row, budget one. Both `[false]` and `[false, true]` decode to 2.
private def singleRow (r : List Bool) : List Bool :=
  delimit (encodeNat 3) ++ delimit (delimit r) ++ encodeNat 1

private def singletonBits := singleRow (delimit [false])
private def repeatedBits := singleRow (delimit [false] ++ delimit [false, true])

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval singletonBits.length ∧ v (singletonBits, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval repeatedBits.length → v (repeatedBits, w) ≠ true) := by
  obtain ⟨p, v, hv, spec⟩ := hittingSet_mem_NP
  refine ⟨p, v, hv, (spec _).mp ?_, fun w hw h => ?_⟩
  · have dec : bitDecode (α := HittingSetInstance) singletonBits = some (3, [[2]], 1) := by
      decide +kernel
    simp only [hittingSetDec, dec, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide, {2}, by decide, by simp⟩
  · have dec : bitDecode (α := HittingSetInstance) repeatedBits = some (3, [[2, 2]], 1) := by
      decide +kernel
    have yes := (spec _).mpr ⟨w, hw, h⟩
    simp [hittingSetDec, dec, WellFormed] at yes

end CSLibExtTest.Complexity.NPComplete.HittingSetMemNP
