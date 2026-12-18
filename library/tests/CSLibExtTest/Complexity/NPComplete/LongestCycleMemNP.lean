/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestCycleMemNP

/-!
# LONGEST CYCLE NP membership tests

The tests decide a square with a chord, whose longest simple cycle has four vertices, against the
bounds four and five, and a triangle among a million vertices, most of them isolated. They extract
the verifier that NP membership provides and check that it accepts a short certificate exactly for
the accepted instances.

The well-formedness, feasibility and infeasibility proofs are adapted from the triangle tests of
`CSLibExtTest.Complexity.NPComplete.LongestCycleDefs`, and the extraction of the verifier from the
last test of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestCycleMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LongestCycle

/-- The square `0, 1, 2, 3` with the chord `(0, 2)` and the bound `K`. -/
private abbrev square (K : ℕ) : LongestCycleInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], K)

-- Well-formedness does not read the bound.
private theorem square_wellFormed (K : ℕ) : WellFormed (square K) :=
  (by unfold WellFormed; decide : WellFormed (square 0))

-- The square itself is a simple cycle with four vertices.
private theorem square_accepted : longestCycleDec (bitEncode (square 4)) = true := by
  classical
  simp only [longestCycleDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨square_wellFormed 4, [0, 1, 2, 3], by decide, le_rfl, by decide, fun j h => ?_,
    fun _ => ?_⟩
  · simp only [List.length_cons, List.length_nil] at h
    rcases j with _ | _ | _ | j
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · omega
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- Four vertices carry no simple cycle with five vertices.
private theorem square_rejected : longestCycleDec (bitEncode (square 5)) = false := by
  classical
  simp only [longestCycleDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨c, hnd, hK, -⟩
  have := hnd.length_le_card
  simp only [Fintype.card_fin] at this
  change 5 ≤ c.length at hK
  omega

/-- A triangle on the vertices `3`, `500000` and `999999` of a million vertices. -/
private abbrev sparse : LongestCycleInstance :=
  (1000000, [(3, 500000), (500000, 999999), (999999, 3)], 3)

private theorem sparse_accepted : longestCycleDec (bitEncode sparse) = true := by
  classical
  simp only [longestCycleDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [3, 500000, 999999], by decide, le_rfl, le_rfl,
    fun j h => ?_, fun _ => ?_⟩
  · simp only [List.length_cons, List.length_nil] at h
    rcases j with _ | _ | j
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    · omega
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- The verifier that NP membership provides accepts a short certificate for the accepted
-- instances and rejects every short certificate for the rejected one.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (square 4)).length ∧
      R (bitEncode (square 4), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sparse).length ∧
      R (bitEncode sparse, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (square 5)).length →
      R (bitEncode (square 5), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := longestCycle_mem_NP
  refine ⟨p, R, hR, (h _).mp square_accepted, (h _).mp sparse_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (square 5), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [square_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.LongestCycleMemNP
