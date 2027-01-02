/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.InfinitePrimeGaps

open Filter MathlibExt.NumberTheory.SmoothNumberGapsInfinitePrimesErdosProblem240Wanted

-- Use the original name and unfold both predicates to check the enumeration and the gap.
example : ∃ P : Set ℕ, P.Infinite ∧ (∀ p ∈ P, p.Prime) ∧
    let a := Nat.nth (fun n => 0 < n ∧ ∀ p ∈ n.primeFactors, p ∈ P)
    Tendsto (fun i => a (i + 1) - a i) atTop atTop :=
  infinitePrimeSetSmoothGapsTendToInfinity_holds

example (P : Set ℕ) : IsSmoothOver P 1 := by
  simp [IsSmoothOver]
