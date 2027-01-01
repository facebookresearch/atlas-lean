/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Subsets

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : Small.Fits [(3, 1), (5, 1), (15, 1)] 1 1 15 := by
  refine ⟨by decide, one_dvd _, [(3, 1), (5, 1)], ?_, by decide, ?_⟩
  · exact List.take_sublist 2 [(3, 1), (5, 1), (15, 1)]
  simp

example : (1 : ℝ) * Small.denominator [(2, 3)] * (∑ x ∈ ({2} : Finset ℕ), (1 : ℝ) / x) ≤
    Small.weight [(2, 3)] 1 1 1 := by
  have h : Small.Fits [(2, 3)] 1 1 2 :=
    ⟨by decide, one_dvd _, [(2, 3)], .refl _, by decide, by simp⟩
  simpa only [Nat.cast_one] using
    Small.weight_bound (d := 1) (l := [(2, 3)]) (by simp) (by decide : 0 < 1) {2} (by simp [h]) 1

end MathlibExt.NumberTheory.EvenPseudoprimeSum
