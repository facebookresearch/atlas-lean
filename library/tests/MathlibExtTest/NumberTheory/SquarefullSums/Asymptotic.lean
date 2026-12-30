/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.Asymptotic

/-!
# The first represented number and the refuted asymptotic
-/

open MathlibExt.NumberTheory.SumsOfTwoSquarefullErdosProblem1081Wanted

example : sumTwoSquarefullCount 2 = 1 := by
  have he : {n : ℕ | n ≤ 2 ∧ ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b} =
      {2} := by
    ext n
    constructor
    · rintro ⟨hn, a, b, ha, hb, he⟩
      have := ha.1
      have := hb.1
      change n = 2
      omega
    · rintro (rfl : n = 2)
      exact ⟨le_rfl, 1, 1, Nat.isKFull_one _, Nat.isKFull_one _, rfl⟩
  rw [sumTwoSquarefullCount, he, Set.ncard_singleton]

example (c : ℝ) (hc : 0 < c) :
    ¬Filter.Tendsto
      (fun x : ℕ => (sumTwoSquarefullCount x : ℝ) / (c * x / Real.sqrt (Real.log x)))
      Filter.atTop (nhds 1) :=
  fun h => sumTwoSquarefullAsymptotic_refuted ⟨c, hc, h⟩
