/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityGraphCountAsymp

open Finset MetaMathlibExt

namespace MathlibExtTest.CoprimalityGraphCount

private def matching : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

/-- Two disjoint pairs require only one power of the logarithm. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |(∑ n ∈ Fintype.piFinset (fun _ : Fin 4 => Icc 1 N),
        if Nat.Coprime (n 0) (n 1) ∧ Nat.Coprime (n 2) (n 3) then (1 : ℝ) else 0) -
      coprimalityDensity matching * (N : ℝ) ^ 4| ≤ C * (N : ℝ) ^ 3 * Real.log N := by
  have hd : (univ.sup fun i : Fin 4 =>
      (matching.filter fun e => e.1 = i ∨ e.2 = i).card) = 1 := by decide
  obtain ⟨C, hC⟩ := coprimality_graph_count_asymp (by decide : 2 ≤ 4) matching (by decide)
  refine ⟨C, fun N hN => ?_⟩
  have h := hC N hN
  rw [hd, pow_one] at h
  simpa [coprimalityIndicator, matching] using h

end MathlibExtTest.CoprimalityGraphCount
