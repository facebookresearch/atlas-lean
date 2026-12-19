/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling
  (MultiprocessorSchedulingInstance Task taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MultiprocessorScheduling (Task taskLength)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultiprocessorSchedulingSpeedFactorsInstance) :
    multiprocessorSchedulingSpeedFactorsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorSchedulingSpeedFactorsFeasible i := by
  simp [multiprocessorSchedulingSpeedFactorsDec, bitDecode_bitEncode]

/-- One task of length `2`, processors of the given speeds, bound `K`. -/
private abbrev one (s : List (ℕ × ℕ)) (K : ℕ) : MultiprocessorSchedulingSpeedFactorsInstance :=
  ([2], s, K)

/-- `toMultiprocessorScheduling` keeps the task lengths and counts the speed records. -/
example : toMultiprocessorScheduling (one [(1, 1), (2, 1)] 1) = ([2], 2, 1) := rfl

/-- The load of processor `p`: `2` if the one task runs there, `0` otherwise. -/
private theorem load (s : List (ℕ × ℕ)) (K : ℕ)
    (f : Task (toMultiprocessorScheduling (one s K)) → Fin s.length) (p : Fin s.length) :
    (∑ t ∈ Finset.univ.filter (fun t => f t = p),
        (taskLength (toMultiprocessorScheduling (one s K)) t : ℚ)) =
      if f ⟨0, Nat.one_pos⟩ = p then 2 else 0 := by
  rw [Finset.sum_filter]
  change ∑ t : Fin 1, (if f t = p then (taskLength (toMultiprocessorScheduling (one s K)) t : ℚ)
    else 0) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  split_ifs <;> rename_i a b <;>
    first | exact absurd a b | exact absurd b a | simp [taskLength, toMultiprocessorScheduling]

/-- On a speed-`1` processor the task takes `2`, within `K = 2`. -/
private theorem slow_two : MultiprocessorSchedulingSpeedFactorsFeasible (one [(1, 1)] 2) := by
  refine ⟨fun _ => 0, fun p => ?_⟩
  rw [load]
  fin_cases p
  norm_num [speed]

/-- On a speed-`1` processor the task takes `2 > 1`. -/
private theorem slow_one : ¬ MultiprocessorSchedulingSpeedFactorsFeasible (one [(1, 1)] 1) := by
  rintro ⟨f, h⟩
  have := h (f ⟨0, Nat.one_pos⟩)
  rw [load] at this
  split_ifs at this with hh
  · have hf : f ⟨0, Nat.one_pos⟩ = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have hl := (f ⟨0, Nat.one_pos⟩).isLt
      change _ < 1 at hl
      show (f ⟨0, Nat.one_pos⟩ : ℕ) = 0
      omega)
    rw [hf] at this
    norm_num [speed] at this
  · exact hh rfl

/-- A second processor of speed `2` runs the task in time `1`. -/
private theorem fast_one :
    MultiprocessorSchedulingSpeedFactorsFeasible (one [(1, 1), (2, 1)] 1) := by
  refine ⟨fun _ => ⟨1, by decide⟩, fun p => ?_⟩
  rw [load]
  fin_cases p <;> norm_num [speed]

/-- The decision problem accepts the encoding of the fast instance. -/
example :
    multiprocessorSchedulingSpeedFactorsDec (bitEncode (one [(1, 1), (2, 1)] 1)) = true := by
  have hw : WellFormed (one [(1, 1), (2, 1)] 1) := by
    unfold WellFormed MultiprocessorScheduling.WellFormed toMultiprocessorScheduling; decide
  simp [multiprocessorSchedulingSpeedFactorsDec, bitDecode_bitEncode, hw, fast_one]

/-- It accepts one speed-`1` processor with `K = 2` and rejects it with `K = 1`. -/
example : multiprocessorSchedulingSpeedFactorsDec (bitEncode (one [(1, 1)] 2)) = true ∧
    WellFormed (one [(1, 1)] 1) ∧
    multiprocessorSchedulingSpeedFactorsDec (bitEncode (one [(1, 1)] 1)) = false := by
  have hw2 : WellFormed (one [(1, 1)] 2) := by
    unfold WellFormed MultiprocessorScheduling.WellFormed toMultiprocessorScheduling; decide
  have hw1 : WellFormed (one [(1, 1)] 1) := by
    unfold WellFormed MultiprocessorScheduling.WellFormed toMultiprocessorScheduling; decide
  refine ⟨?_, hw1, ?_⟩
  · simp [multiprocessorSchedulingSpeedFactorsDec, bitDecode_bitEncode, hw2, slow_two]
  · simp [multiprocessorSchedulingSpeedFactorsDec, bitDecode_bitEncode, slow_one]

/-- Malformed: the first speed factor is `2`, not `1`, though the task then fits in time `1`. -/
example : MultiprocessorSchedulingSpeedFactorsFeasible (one [(2, 1)] 1) ∧
    ¬ WellFormed (one [(2, 1)] 1) := by
  refine ⟨⟨fun _ => 0, fun p => ?_⟩, by
    unfold WellFormed MultiprocessorScheduling.WellFormed toMultiprocessorScheduling; decide⟩
  rw [load]
  fin_cases p
  norm_num [speed]

/-- Malformed: a speed factor below `1`, or a zero denominator. -/
example : ¬ WellFormed (one [(1, 1), (1, 2)] 1) ∧ ¬ WellFormed (one [(1, 1), (1, 0)] 1) := by
  unfold WellFormed MultiprocessorScheduling.WellFormed toMultiprocessorScheduling; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorSchedulingSpeedFactorsDec [true] = false := by
  have h : bitDecode (α := MultiprocessorSchedulingSpeedFactorsInstance) [true] = none := rfl
  simp [multiprocessorSchedulingSpeedFactorsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
