/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumTestSetMemNP

/-!
# MINIMUM TEST SET NP membership tests

The tests decide an instance whose two tests separate its three elements, the same instance with
the bound `1`, and a raw instance whose only test writes the number `2` twice, in two different
ways; they extract the verifier that NP membership provides and run it on these inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTestSetMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet

private theorem feasible_iff_sublists (i : MinimumTestSetInstance) :
    MinimumTestSetFeasible i ↔ ∃ T ∈ i.2.1.sublists, T.length ≤ i.2.2 ∧
      ∀ a < i.1, ∀ b < i.1, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s) := by
  simp only [MinimumTestSetFeasible, List.mem_sublists]

-- The tests `{0}` and `{1}` separate every pair of elements of `{0, 1, 2}`.
private def separated : MinimumTestSetInstance := (3, [[0], [1]], 2)

set_option synthInstance.maxSize 1024 in
private theorem separated_accepted : minimumTestSetDec (bitEncode separated) = true := by
  simp only [minimumTestSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed separated; decide, [[0], [1]], by decide, by decide, by decide⟩

-- With the bound `1`, a single test cannot separate the three pairs of `{0, 1, 2}`.
private def tooFew : MinimumTestSetInstance := (3, [[0], [1]], 1)

set_option synthInstance.maxSize 4096 in
private theorem tooFew_rejected : minimumTestSetDec (bitEncode tooFew) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [minimumTestSetDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  have hf := h.2
  rw [feasible_iff_sublists] at hf
  revert hf
  decide

-- The instance `(3, [[2, 2]], 1)` with the second `2` written as the bit string `false`: the
-- binary decoder reads a missing leading bit as `1`, so `false` and `false, true` both mean `2`.
private def twoSpellings : List Bool :=
  delimit (Computability.encodeNat 3) ++
    (delimit (delimit (delimit [false, true] ++ delimit [false])) ++ Computability.encodeNat 1)

private theorem twoSpellings_decode :
    bitDecode (α := MinimumTestSetInstance) twoSpellings = some (3, [[2, 2]], 1) := by
  rfl

private theorem twoSpellings_rejected : minimumTestSetDec twoSpellings = false := by
  simp [minimumTestSetDec, twoSpellings_decode, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode separated).length ∧ R (bitEncode separated, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode tooFew).length →
      R (bitEncode tooFew, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval twoSpellings.length → R (twoSpellings, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumTestSet_mem_NP
  refine ⟨p, R, hR, (h _).mp separated_accepted, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode tooFew, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [tooFew_rejected] at ha
      contradiction
  · cases hr : R (twoSpellings, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [twoSpellings_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumTestSetMemNP
