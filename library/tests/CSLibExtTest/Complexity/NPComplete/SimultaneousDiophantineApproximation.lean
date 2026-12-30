/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to good simultaneous Diophantine approximation

The same polynomial-time map handles the empty conjunction, an empty clause, and an
incomplete SAT code. The target tests cover a signed numerator, a tie at the tolerance,
the empty search interval, and malformed rational codes.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimultaneousDiophantineApproximation

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed satDec simultaneousDiophantineApproximationDec :=
  satDec_polyManyOneRed_simultaneousDiophantineApproximation

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simultaneousDiophantineApproximationDec (f (encodeCNF [])) = true ∧
    simultaneousDiophantineApproximationDec (f (encodeCNF [[]])) = false ∧
    simultaneousDiophantineApproximationDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simultaneousDiophantineApproximation
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

-- These checks rely on the definitions themselves, not the characterisation lemmas.
example (i : SimultaneousDiophantineApproximationInstance) :
    WellFormed i ↔ i.1 ≠ [] ∧ (∀ a ∈ i.1, 0 < a.2) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 := Iff.rfl

example (x : List Bool)
    (h : bitDecode (α := SimultaneousDiophantineApproximationInstance) x = none) :
    simultaneousDiophantineApproximationDec x = false := by
  unfold simultaneousDiophantineApproximationDec
  simp [h]

example : simultaneousDiophantineApproximationDec (bitEncode
    (([((0, 1), 2)], 1, 1, 2) : SimultaneousDiophantineApproximationInstance)) = true := by
  rw [simultaneousDiophantineApproximationDec_iff]
  refine ⟨_, bitDecode_bitEncode _, ?_, ?_⟩
  · simp [wellFormed_iff]
  rw [simultaneousDiophantineApproximationFeasible_iff]
  refine ⟨1, le_rfl, le_rfl, fun r _ => ?_⟩
  rw [abs_sub_comm]
  exact abs_sub_round _

example : ¬ SimultaneousDiophantineApproximationFeasible ([((0, 1), 2)], 1, 1, 3) := by
  rw [simultaneousDiophantineApproximationFeasible_iff]
  rintro ⟨Q, h, h', hp⟩
  obtain rfl : Q = 1 := Nat.le_antisymm h' h
  have := hp ((0, 1), 2) (by simp)
  norm_num [RatCode.val_eq, round_eq] at this

example : ¬ SimultaneousDiophantineApproximationFeasible ([((1, 0), 1)], 0, 1, 2) := by
  rw [simultaneousDiophantineApproximationFeasible_iff]
  rintro ⟨Q, h, h', -⟩
  exact Nat.not_succ_le_zero 0 (h.trans h')

example : simultaneousDiophantineApproximationDec (bitEncode
    (([((1, 0), 0)], 1, 1, 2) : SimultaneousDiophantineApproximationInstance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, simultaneousDiophantineApproximationDec_iff]
  simp [wellFormed_iff]

end CSLibExtTest.Complexity.NPComplete.SimultaneousDiophantineApproximation
