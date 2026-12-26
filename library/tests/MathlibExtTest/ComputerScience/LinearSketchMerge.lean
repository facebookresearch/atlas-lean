/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.LinearSketchMerge
import Mathlib.Tactic.IntervalCases

/-!
# Signed updates, prefix bounds and repeated elements
-/

namespace MathlibExtTest.ComputerScience.LinearSketchMerge

open MathlibExt.Probability.Streaming
open scoped Matrix

variable {s k : ℕ} {R S : Type*} [CommRing S]

private def plus : List (Fin 1 × ℤ) := [(0, 1)]
private def minus : List (Fin 1 × ℤ) := [(0, -1)]

-- A deletion from the empty stream produces the negative column of the matrix.
example (L : LinearSketch 1 R S s k 1) (r : R) :
    L.decode r (L.algo.step r (L.algo.init r) (0, -1)) = -(L.matrix r *ᵥ Pi.single 0 1) := by
  have he : IsTurnstileStream 1 ([] : List (Fin 1 × ℤ)) := by
    intro j hj
    simp [frequencyVector]
  have hm : IsTurnstileStream 1 minus := by
    intro j hj
    change j ≤ 1 at hj
    interval_cases j <;> decide
  have h := L.decode_delete r [] 0 he hm
  have hz : (fun i => (frequencyVector ([] : List (Fin 1 × ℤ)) i : S)) = 0 := by
    funext i
    simp [frequencyVector]
  rw [L.decode_eq r [] he, hz, Matrix.mulVec_zero, zero_sub] at h
  exact h

-- A negative prefix and a positive suffix cancel, independently of the encoding.
example (L : LinearSketch 1 R S s k 1) (r : R) :
    L.encode (L.decode r (L.algo.step r (L.algo.init r) (0, -1)) +
      L.decode r (L.algo.step r (L.algo.init r) (0, 1))) =
      L.algo.step r (L.algo.step r (L.algo.init r) (0, -1)) (0, 1) := by
  apply (L.merge_correct r minus plus ?_ ?_ ?_).1
  all_goals
    intro j hj
    simp [minus, plus] at hj
    interval_cases j <;> decide

-- Each input satisfies bound one, but the doubled frequency does not.
example : IsTurnstileStream 1 plus ∧ ¬IsTurnstileStream 1 (plus ++ plus) := by
  constructor
  · intro j hj
    change j ≤ 1 at hj
    interval_cases j <;> decide
  · intro h
    exact absurd (h 2 (by decide) 0) (by decide)

-- At bound two, the second moment of the summed input is four.
example (L : LinearSketch 1 R S s k 2) (r : R) :
    momentPow (frequencyVector plus + frequencyVector plus) 2 = 4 := by
  have h : IsTurnstileStream 2 plus := by
    intro j hj
    change j ≤ 1 at hj
    interval_cases j <;> decide
  have hh : IsTurnstileStream 2 (plus ++ plus) := by
    intro j hj
    change j ≤ 2 at hj
    interval_cases j <;> decide
  have hi : IsInsertionOnly plus := by
    unfold IsInsertionOnly plus
    decide
  have hp := ((L.merge_correct r plus plus h h hh).2.2 hi hi).2 2 (by decide)
  have hc : freqMoment 2 ((plus ++ plus).map Prod.fst) = 4 := by decide
  simpa only [hc, Nat.cast_ofNat] using hp

end MathlibExtTest.ComputerScience.LinearSketchMerge
