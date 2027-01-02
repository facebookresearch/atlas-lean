/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic
import MathlibExt.NumberTheory.BoundedGapUnitSumErdosProblem299

/-!
# Tests for unit sums along bounded-gap sequences

`MathlibExt.NumberTheory.BoundedGapUnitSumErdosProblem299Wanted.boundedGapSequenceAvoidsUnitSum_refuted`
is applied to the odd numbers and to the multiples of `5`.
-/

namespace MathlibExtTest.NumberTheory.BoundedGapUnitSumErdosProblem299

open MathlibExt.NumberTheory.BoundedGapUnitSumErdosProblem299Wanted

/-- Every strictly increasing sequence of positive integers with bounded gaps has a unit sum. -/
private theorem exists_unitSum (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (K : ℕ) (hK : ∀ i, a (i + 1) - a i ≤ K) : ∃ S : Finset ℕ, ∑ i ∈ S, (1 : ℚ) / a i = 1 := by
  by_contra h
  push Not at h
  exact boundedGapSequenceAvoidsUnitSum_refuted ⟨a, ha, hpos, ⟨K, hK⟩, h⟩

/-- Some finite set of odd numbers has reciprocal sum `1`. -/
example : ∃ S : Finset ℕ, ∑ i ∈ S, (1 : ℚ) / ((2 * i + 1 : ℕ) : ℚ) = 1 :=
  exists_unitSum (fun i => 2 * i + 1) (fun a b hab => by simp only; omega) (fun i => by omega) 2
    (fun i => by omega)

/-- Some finite set of positive multiples of `5` has reciprocal sum `1`. -/
example : ∃ S : Finset ℕ, ∑ i ∈ S, (1 : ℚ) / ((5 * (i + 1) : ℕ) : ℚ) = 1 :=
  exists_unitSum (fun i => 5 * (i + 1)) (fun a b hab => by simp only; omega) (fun i => by omega) 5
    (fun i => by omega)

#print axioms boundedGapSequenceAvoidsUnitSum_refuted

end MathlibExtTest.NumberTheory.BoundedGapUnitSumErdosProblem299
