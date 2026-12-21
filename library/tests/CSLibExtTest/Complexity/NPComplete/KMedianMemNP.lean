/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KMedianMemNP

/-!
# k-MEDIAN (GENERALIZED, NONMETRIC) NP membership tests

The tests extract the verifier that NP membership provides: it accepts a short certificate for a
yes-instance and for the same instance with its budget written as a binary payload that ends in
`false`, and it rejects every short certificate for a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.KMedianMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KMedian

-- The instances and the proofs of `yes_feasible` and `no_rejected` are adapted from the examples of
-- `CSLibExtTest.Complexity.NPComplete.KMedianDefs`; the last example follows the last one of
-- `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

-- Three clients and two locations: opening both locations costs `1 + 1 + 1 = 3 ≤ 5`.
private def yes : KMedianInstance := ([[1, 5], [5, 1], [1, 4]], 2, 5)

private theorem yes_feasible : WellFormed yes ∧ KMedianFeasible yes :=
  ⟨by unfold WellFormed; decide, [0, 1], by decide, by decide, by decide, [0, 1, 0], rfl,
    by decide, by decide⟩

private theorem yes_accepted : kMedianDec (bitEncode yes) = true := by
  simp only [kMedianDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact yes_feasible

-- The same instance with the budget `5` written as `[true, false]`, which the binary decoder reads
-- as `1 + 2²`, instead of its canonical form `[true, false, true]`.
private def yes' : List Bool :=
  delimit (bitEncode ([[1, 5], [5, 1], [1, 4]] : List (List ℕ))) ++
    (delimit (bitEncode (2 : ℕ)) ++ [true, false])

private theorem yes'_accepted : kMedianDec yes' = true := by
  have hd : bitDecode (α := KMedianInstance) yes' = some yes := rfl
  simp only [kMedianDec, hd, decide_eq_true_eq]
  exact yes_feasible

-- With one location the cost is `1 + 5 + 1 = 7` (location `0`) or `5 + 1 + 4 = 10`
-- (location `1`), above the budget `6`.
private def no : KMedianInstance := ([[1, 5], [5, 1], [1, 4]], 1, 6)

private theorem no_rejected : kMedianDec (bitEncode no) = false := by
  simp only [kMedianDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, fs, -, hlen, hlt, assign, -, hmem, hsum⟩
  rcases fs with _ | ⟨x, _ | ⟨y, fs⟩⟩
  · simpa using hmem 0 (by decide)
  · have hx : x < 2 := hlt x (by simp)
    have h0 : assign.getD 0 0 = x := by simpa using hmem 0 (by decide)
    have h1 : assign.getD 1 0 = x := by simpa using hmem 1 (by decide)
    have h2 : assign.getD 2 0 = x := by simpa using hmem 2 (by decide)
    simp only [no, List.length_cons, List.length_nil, zero_add, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, h0, h1, h2] at hsum
    rcases x with _ | _ | x
    · simp at hsum
    · simp at hsum
    · omega
  · simp [no] at hlen

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yes'.length ∧ R (yes', w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := kMedian_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yes'_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.KMedianMemNP
