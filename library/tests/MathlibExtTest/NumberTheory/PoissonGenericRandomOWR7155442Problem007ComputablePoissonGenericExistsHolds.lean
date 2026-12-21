/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007ComputablePoissonGenericExistsHolds

/-!
# Tests for computable Poisson generic sequences
-/

open Filter Topology
open MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted

-- A single computable sequence realizes both the missing-word and double-hit limits.
example : ∃ x : ℕ → Bool, Computable x ∧
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter fun w : Fin n → Bool => occurrences x (2 ^ n) n w = 0).card : ℝ) /
        2 ^ n) atTop (𝓝 (Real.exp (-1))) ∧
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter fun w : Fin n → Bool => occurrences x (2 * 2 ^ n) n w = 2).card : ℝ) /
        2 ^ n) atTop (𝓝 (Real.exp (-2) * 2)) := by
  obtain ⟨x, hc, hg⟩ := computablePoissonGenericExists_holds
  refine ⟨x, hc, ?_, ?_⟩
  · have he (n : ℕ) : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by
      norm_cast
      exact Nat.floor_natCast _
    simpa [he] using hg 1 (by norm_num) 0
  · have he (n : ℕ) : ⌊(2 : ℝ) * 2 ^ n⌋₊ = 2 * 2 ^ n := by
      norm_cast
      exact Nat.floor_natCast _
    have h := hg 2 (by norm_num) 2
    rw [show Real.exp (-2) * 2 ^ 2 / (Nat.factorial 2 : ℝ) = Real.exp (-2) * 2 by
      norm_num [Nat.factorial]; ring] at h
    simpa only [he] using h
