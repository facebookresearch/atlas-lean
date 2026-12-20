/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of feasible instances. -/
example (i : ParallelMachinesDeadlinesInstance) :
    parallelMachinesDeadlinesDec (bitEncode i) = true ↔ ParallelMachinesDeadlinesFeasible i := by
  simp [parallelMachinesDeadlinesDec, bitDecode_bitEncode]

/-- Jobs `(p, d)` on `m` machines. -/
private abbrev jobs (l : List (ℕ × ℕ)) (m : ℕ) : ParallelMachinesDeadlinesInstance := (l, m)

/-- One machine runs `(1, 1)` at `0` and `(1, 2)` at `1`. -/
private theorem staggered : ParallelMachinesDeadlinesFeasible (jobs [(1, 1), (1, 2)] 1) :=
  ⟨[0, 1], rfl, [0, 0], rfl, by decide, by decide, by decide⟩

/-- Two jobs due at `1` both start at `0`, so one machine cannot run them. -/
private theorem crowded : ¬ ParallelMachinesDeadlinesFeasible (jobs [(1, 1), (1, 1)] 1) := by
  rintro ⟨s, -, μ, -, hμ, hd, hdisj⟩
  have d0 := hd 0 (by decide)
  have d1 := hd 1 (by decide)
  have m0 := hμ 0 (by decide)
  have m1 := hμ 1 (by decide)
  change s.getD 0 0 + 1 ≤ 1 at d0
  change s.getD 1 0 + 1 ≤ 1 at d1
  change μ.getD 0 0 < 1 at m0
  change μ.getD 1 0 < 1 at m1
  have := hdisj 0 (by decide) 1 (by decide) (by decide) (by omega)
  change s.getD 0 0 + 1 ≤ s.getD 1 0 ∨ s.getD 1 0 + 1 ≤ s.getD 0 0 at this
  omega

/-- A second machine runs both jobs at `0`. -/
example : ParallelMachinesDeadlinesFeasible (jobs [(1, 1), (1, 1)] 2) :=
  ⟨[0, 0], rfl, [0, 1], rfl, by decide, by decide, by decide⟩

/-- With no machine only the empty job list is feasible. -/
example : ParallelMachinesDeadlinesFeasible (jobs [] 0) ∧
    ¬ ParallelMachinesDeadlinesFeasible (jobs [(1, 5)] 0) :=
  ⟨⟨[], rfl, [], rfl, by decide, by decide, by decide⟩,
    fun ⟨_, _, _, _, hμ, _⟩ => absurd (hμ 0 (by decide)) (by simp)⟩

/-- The decision problem accepts the staggered jobs and rejects the crowded ones. -/
example : parallelMachinesDeadlinesDec (bitEncode (jobs [(1, 1), (1, 2)] 1)) = true ∧
    parallelMachinesDeadlinesDec (bitEncode (jobs [(1, 1), (1, 1)] 1)) = false :=
  ⟨by simp [parallelMachinesDeadlinesDec, bitDecode_bitEncode, staggered],
    by simp [parallelMachinesDeadlinesDec, bitDecode_bitEncode, crowded]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : parallelMachinesDeadlinesDec [true] = false := by
  have h : bitDecode (α := ParallelMachinesDeadlinesInstance) [true] = none := rfl
  simp [parallelMachinesDeadlinesDec, h]

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
