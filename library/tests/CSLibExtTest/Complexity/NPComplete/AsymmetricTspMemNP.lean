/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AsymmetricTspMemNP

/-!
# TRAVELING SALESPERSON (ASYMMETRIC) NP membership tests

The tests decide three cities whose tour `0 → 1 → 2 → 0` has length `3` while the reverse tour
has length `15`, accepted with bound `3`; two cities whose two directed edges weigh `1` and `2`,
rejected with bound `2`, since every tour uses both edges; and they extract the verifier that NP
membership provides.

`twoCities` and its rejection follow `twoCities` and `twoCities_infeasible` of the test module
`CSLibExtTest.Complexity.NPComplete.AsymmetricTspDefs`, and the extraction of the verifier follows
the last example of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.AsymmetricTspMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

-- The tour `0 → 1 → 2 → 0` has length `3`, its reverse `15`.
private def threeCities : AsymmetricTspInstance := (3, [[0, 1, 5], [5, 0, 1], [1, 5, 0]], 3)

-- Both tours use the edges `0 → 1` and `1 → 0`, of total weight `3`.
private def twoCities : AsymmetricTspInstance := (2, [[0, 1], [2, 0]], 2)

private theorem threeCities_accepted :
    asymmetricTspDec (bitEncode threeCities) = true := by
  simp only [asymmetricTspDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed threeCities; decide, [0, 1, 2], by decide, rfl, by decide,
    by decide⟩

private theorem twoCities_rejected : asymmetricTspDec (bitEncode twoCities) = false := by
  simp only [asymmetricTspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, tour, -, hlen, hall, hB⟩
  match tour, hlen, hall, hB with
  | [a, b], _, hall, hB =>
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    rcases h0 with rfl | rfl <;> rcases h1 with h | h <;>
      first
      | exact absurd h (by decide)
      | (subst h; revert hB; decide)

example : ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ q.eval (bitEncode threeCities).length ∧
      R (bitEncode threeCities, w) = true) ∧
    (∀ w : List Bool, w.length ≤ q.eval (bitEncode twoCities).length →
      R (bitEncode twoCities, w) = false) := by
  obtain ⟨q, R, hR, h⟩ := asymmetricTsp_mem_NP
  refine ⟨q, R, hR, (h _).mp threeCities_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode twoCities, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoCities_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.AsymmetricTspMemNP
