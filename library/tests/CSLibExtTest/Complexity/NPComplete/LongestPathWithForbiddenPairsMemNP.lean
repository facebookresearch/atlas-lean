/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LongestPathWithForbiddenPairsMemNP

/-!
# LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP: tests

The theorem in the form stated for the problem; the verifier on the path `0 - 1 - 2`, with and
without forbidden pairs, against several certificates, and on malformed instances; raw inputs that
write one number in two ways, which the verifier reads by their values; and the verifier that NP
membership provides, on a yes-instance and a no-instance.

The instance `path` and the proof of `forbidden_infeasible` are copied, and `free_accepted` is
adapted, from the tests of `CSLibExt.Complexity.NPComplete.LongestPathWithForbiddenPairsDefs`; the
last example follows the last example of the tests of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestPathWithForbiddenPairsMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs

-- The theorem, in the form stated for the problem.
example : longestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP :=
  longestPathWithForbiddenPairs_mem_NP

-- The path `0 - 1 - 2` with forbidden pairs `C`, asking for a path of `2` edges.
private abbrev path (C : List (ℕ × ℕ)) : LongestPathWithForbiddenPairsInstance :=
  (3, [(0, 1), (1, 2)], C, 2)

/-! ### The verifier on encoded instances and certificates -/

-- Without forbidden pairs, the verifier accepts the whole path, in either direction.
example : verify checkRaw (bitEncode (path []), bitEncode ([0, 1, 2] : List ℕ)) = true := by
  decide +kernel

example : verify checkRaw (bitEncode (path []), bitEncode ([2, 1, 0] : List ℕ)) = true := by
  decide +kernel

-- It rejects a path with one edge, two non-adjacent consecutive vertices and a repeated vertex.
example : verify checkRaw (bitEncode (path []), bitEncode ([0, 1] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode (path []), bitEncode ([1, 0, 2] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode (path []), bitEncode ([0, 1, 0] : List ℕ)) = false := by
  decide +kernel

-- It rejects a vertex out of range: the last vertex `3` of `0, 1, 2, 3` equals the vertex count,
-- so the pairs `(2, 3)` and `(3, 3)` of the lockstep reading pass as pairs with the sentinel, and
-- the range test fails.
example : verify checkRaw (bitEncode (path []), bitEncode ([0, 1, 2, 3] : List ℕ)) = false := by
  decide +kernel

-- The forbidden pair `(0, 2)` rules the whole path out, while the pair `(1, 1)` forbids nothing.
example : verify checkRaw (bitEncode (path [(0, 2)]), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode (path [(1, 1)]), bitEncode ([0, 1, 2] : List ℕ)) = true := by
  decide +kernel

-- With the bound `1`, the path `0, 1` avoids the forbidden pair `(0, 2)`.
example : verify checkRaw (bitEncode ((3, [(0, 1), (1, 2)], [(0, 2)], 1) :
    LongestPathWithForbiddenPairsInstance), bitEncode ([0, 1] : List ℕ)) = true := by
  decide +kernel

-- Malformed instances are rejected whatever the certificate: an edge listed in both directions, a
-- repeated edge, a loop, a forbidden pair out of range and the bound `0`.
example : verify checkRaw (bitEncode ((3, [(0, 1), (1, 0), (1, 2)], [], 2) :
    LongestPathWithForbiddenPairsInstance), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode ((3, [(0, 1), (1, 2), (0, 1)], [], 2) :
    LongestPathWithForbiddenPairsInstance), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode ((3, [(0, 1), (1, 2), (2, 2)], [], 2) :
    LongestPathWithForbiddenPairsInstance), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode (path [(0, 5)]), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

example : verify checkRaw (bitEncode ((3, [(0, 1), (1, 2)], [], 0) :
    LongestPathWithForbiddenPairsInstance), bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

/-! ### Raw inputs that write a number in two ways -/

-- The bits `[false]` decode to `2`, like the canonical code `[false, true]` of `2`: the decoder
-- adds a most significant bit `true` to a payload that ends with `false`.
example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by decide

-- A raw edge `(u, v)` and a raw instance, from raw payloads.
private def rawEdge (u v : List Bool) : List Bool := delimit u ++ v

private def rawInstance (n : List Bool) (E C : List (List Bool)) (K : List Bool) : List Bool :=
  delimit n ++ (delimit (E.map delimit).flatten ++ (delimit (C.map delimit).flatten ++ K))

-- The path `0 - 1 - 2` with its edge `(1, 2)` written as `(1, [false])`, and the bound `2`.
private def rawPath : List Bool :=
  rawInstance (encodeNat 3) [rawEdge [] [true], rawEdge [true] [false]] [] (encodeNat 2)

example : bitDecode (α := LongestPathWithForbiddenPairsInstance) rawPath = some (path []) := by
  decide +kernel

-- The verifier reads the edge by its value and accepts the whole path; the certificate may write
-- `2` as `[false]` too.
example : verify checkRaw (rawPath, bitEncode ([0, 1, 2] : List ℕ)) = true := by
  decide +kernel

example : verify checkRaw (rawPath, delimit [] ++ delimit [true] ++ delimit [false]) = true := by
  decide +kernel

-- A certificate that writes the vertex `2` in both ways repeats it, so the verifier rejects it,
-- although no two of its frames are equal.
example : verify checkRaw
    (bitEncode (path []), delimit [false, true] ++ delimit [true] ++ delimit [false]) = false := by
  decide +kernel

-- An edge list that writes the edge `(1, 2)` once canonically and once as `(1, [false])` repeats
-- it, so the instance is malformed and the verifier rejects it, although no two of its frames are
-- equal.
example : verify checkRaw (rawInstance (encodeNat 3)
    [rawEdge [] [true], rawEdge [true] [false, true], rawEdge [true] [false]] [] (encodeNat 2),
    bitEncode ([0, 1, 2] : List ℕ)) = false := by
  decide +kernel

/-! ### The verifier that NP membership provides -/

-- Without forbidden pairs the whole path `0, 1, 2` qualifies.
private theorem free_accepted : longestPathWithForbiddenPairsDec (bitEncode (path [])) = true := by
  have hw : WellFormed (path []) := by unfold WellFormed; decide
  have hf : LongestPathWithForbiddenPairsFeasible (path []) :=
    ⟨[0, 1, 2], by decide, by decide, by decide, by decide, by simp⟩
  simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode, hw, hf]

-- A path with three distinct vertices below `3` uses all of `0, 1, 2`, including the forbidden
-- pair `(0, 2)`.
private theorem forbidden_infeasible :
    ¬ LongestPathWithForbiddenPairsFeasible (path [(0, 2)]) := by
  rintro ⟨p, hlen, hnd, hlt, -, hc⟩
  have hsub : p.toFinset ⊆ Finset.range 3 := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hcard : (Finset.range 3).card ≤ p.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range]
    exact hlen
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have h0 : 0 ∈ p := List.mem_toFinset.mp (heq ▸ by simp)
  have h2 : 2 ∈ p := List.mem_toFinset.mp (heq ▸ by simp)
  exact absurd (hc _ (List.mem_singleton_self _) h0 h2) (by decide)

private theorem forbidden_rejected :
    longestPathWithForbiddenPairsDec (bitEncode (path [(0, 2)])) = false := by
  simp [longestPathWithForbiddenPairsDec, bitDecode_bitEncode, forbidden_infeasible]

-- A verifier with a polynomial bound accepts some short certificate for the yes-instance and
-- every short certificate for the no-instance fails it.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path [])).length ∧
      R (bitEncode (path []), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (path [(0, 2)])).length →
      R (bitEncode (path [(0, 2)]), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := longestPathWithForbiddenPairs_mem_NP
  refine ⟨p, R, hR, (h _).mp free_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (path [(0, 2)]), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [forbidden_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.LongestPathWithForbiddenPairsMemNP
