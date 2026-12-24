/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingMemNP

/-!
# SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES NP membership tests

The tests extract the verifier that NP membership provides. It accepts, with some certificate
within the polynomial bound, a feasible instance whose jobs run one after the other and a feasible
instance with two equal jobs of processing time `0` started at the same time, and it rejects every
certificate within that bound for an infeasible instance.

The feasibility and infeasibility proofs are adapted from those in
`CSLibExtTest.Complexity.NPComplete.ReleaseDeadlinesSchedulingDefs`, and the extraction of the
verifier from the last test in `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ReleaseDeadlinesSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling

-- Jobs `(2, 0, 3)` and `(1, 1, 3)`: the start times `0` and `2` meet both deadlines.
private abbrev chain : ReleaseDeadlinesSchedulingInstance := [(2, 0, 3), (1, 1, 3)]

private theorem chain_accepted : releaseDeadlinesSchedulingDec (bitEncode chain) = true := by
  have hf : ReleaseDeadlinesSchedulingFeasible chain := ⟨[0, 2], rfl, by decide, by decide⟩
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode, hf]

-- Two equal jobs `(0, 1, 1)`: both start at `1`, and jobs of processing time `0` do not overlap.
private abbrev zeros : ReleaseDeadlinesSchedulingInstance := [(0, 1, 1), (0, 1, 1)]

private theorem zeros_accepted : releaseDeadlinesSchedulingDec (bitEncode zeros) = true := by
  have hf : ReleaseDeadlinesSchedulingFeasible zeros := ⟨[1, 1], rfl, by decide, by decide⟩
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode, hf]

-- Jobs `(2, 0, 2)` and `(1, 1, 2)`: the first runs during `[0, 2)` and the second, released at
-- `1` with deadline `2`, during `[1, 2)`, so they overlap.
private abbrev clash : ReleaseDeadlinesSchedulingInstance := [(2, 0, 2), (1, 1, 2)]

private theorem clash_rejected : releaseDeadlinesSchedulingDec (bitEncode clash) = false := by
  have hf : ¬ ReleaseDeadlinesSchedulingFeasible clash := by
    rintro ⟨st, -, hb, hd⟩
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    have h01 := hd 0 (by decide) 1 (by decide) (by decide)
    simp at h0 h1 h01
    omega
  simp [releaseDeadlinesSchedulingDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode chain).length ∧
      R (bitEncode chain, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode zeros).length ∧
      R (bitEncode zeros, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode clash).length →
      R (bitEncode clash, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := releaseDeadlinesScheduling_mem_NP
  refine ⟨p, R, hR, (h _).mp chain_accepted, (h _).mp zeros_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode clash, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [clash_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ReleaseDeadlinesSchedulingMemNP
