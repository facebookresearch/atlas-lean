/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanMemNP

/-!
# BOTTLENECK TRAVELING SALESMAN NP membership tests

Four cities on a ring: neighbours on the ring are at distance `1` and opposite cities at distance
`2`. With bound `1`, going round the ring is a tour within the bound. Raising one entry of the
matrix breaks its symmetry, which makes the instance malformed. The verifier that NP membership
provides accepts a certificate of polynomial length on the ring and none on the skewed ring.
-/

namespace CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman

-- The ring `0 - 1 - 2 - 3 - 0`, with bound `1`.
private def ring : BottleneckTravelingSalesmanInstance :=
  (4, [[0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1], [1, 2, 1, 0]], 1)

-- The ring with the distance from city `0` to city `1` raised to `3`.
private def skewRing : BottleneckTravelingSalesmanInstance :=
  (4, [[0, 3, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1], [1, 2, 1, 0]], 1)

private theorem ring_yes : bottleneckTravelingSalesmanDec (bitEncode ring) = true := by
  have key : WellFormed ring ∧ BottleneckTravelingSalesmanFeasible ring :=
    ⟨by unfold WellFormed ring; decide, [0, 1, 2, 3], by decide, by decide⟩
  simpa only [bottleneckTravelingSalesmanDec, bitDecode_bitEncode, decide_eq_true_eq] using key

private theorem skewRing_no : bottleneckTravelingSalesmanDec (bitEncode skewRing) ≠ true := by
  classical
  intro h
  simp only [bottleneckTravelingSalesmanDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  exact absurd (h.1.2.2.2.1 0 (by decide) 1 (by decide)) (by decide)

/-- Some polynomial-time verifier accepts a certificate of polynomial length on the ring and none
on the skewed ring. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode ring).length ∧ R (bitEncode ring, w)) ∧
    ¬ ∃ w, w.length ≤ p.eval (bitEncode skewRing).length ∧ R (bitEncode skewRing, w) := by
  obtain ⟨p, R, hR, h⟩ := bottleneckTravelingSalesman_mem_NP
  exact ⟨p, R, hR, (h _).1 ring_yes, fun hw => skewRing_no ((h _).2 hw)⟩

end CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanMemNP
