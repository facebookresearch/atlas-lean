/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsistentFaultSetMemNP

/-!
# CONSISTENT FAULT SET NP membership tests

The tests decide a system with one faulty unit, a system that needs two faulty units, under the
bounds `1` and `2`, and an instance that lists one arc twice by writing a unit in two ways, and
they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsistentFaultSetMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet

-- Unit `0` reports unit `1` faulty, unit `1` reports on unit `2`, and unit `2` reports unit `0`
-- fault-free: `F = {1}` is consistent.
private def ring : ConsistentFaultSetInstance :=
  (3, [((0, 1), true), ((1, 2), true), ((2, 0), false)], 1)

private theorem ring_accepted : consistentFaultSetDec (bitEncode ring) = true := by
  classical
  simp only [consistentFaultSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold ring
  exact ⟨by unfold WellFormed; decide, {1}, by decide, by decide⟩

-- Unit `0` reports unit `1` faulty and unit `2` reports unit `3` faulty: every consistent fault
-- set has at least two units.
private def pairs (t : ℕ) : ConsistentFaultSetInstance :=
  (4, [((0, 1), true), ((2, 3), true)], t)

example : consistentFaultSetDec (bitEncode (pairs 1)) = false := by
  classical
  simp only [consistentFaultSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  unfold WellFormed ConsistentFaultSetFeasible pairs
  decide

example : consistentFaultSetDec (bitEncode (pairs 2)) = true := by
  classical
  simp only [consistentFaultSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold pairs
  exact ⟨by unfold WellFormed; decide, {1, 3}, by decide, by decide⟩

-- The arc `(0, 2)` listed twice: the second time the unit `2` is written `[false]`, which the
-- binary decoder of natural numbers reads as `2`, like the canonical code `[false, true]`.
private def twice : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++
    delimit (delimit (delimit (delimit (bitEncode (0 : ℕ)) ++ bitEncode (2 : ℕ)) ++ [false]) ++
      delimit (delimit (delimit (bitEncode (0 : ℕ)) ++ [false]) ++ [false])) ++
    bitEncode (1 : ℕ)

private theorem twice_decode : bitDecode (α := ConsistentFaultSetInstance) twice =
    some (3, [((0, 2), false), ((0, 2), false)], 1) := by
  decide

example : twice ≠
    bitEncode ((3, [((0, 2), false), ((0, 2), false)], 1) : ConsistentFaultSetInstance) := by
  decide

private theorem twice_rejected : consistentFaultSetDec twice = false := by
  classical
  simp [consistentFaultSetDec, twice_decode, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ring).length ∧ R (bitEncode ring, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval twice.length → R (twice, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := consistentFaultSet_mem_NP
  refine ⟨p, R, hR, (h _).mp ring_accepted, fun w hw => ?_⟩
  cases hr : R (twice, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twice_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ConsistentFaultSetMemNP
