/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallModularInversesSums
import Mathlib.Tactic.NormNum

/-!
# Tests for bounded sums of modular inverses

A single bound at exponent one half works for two different nonzero residues at different primes.
-/

open MathlibExt.NumberTheory.SmallModularInversesSumsErdosProblem1180Wanted

example : ∃ C : ℕ,
    (∃ s : Multiset ℕ, s.card ≤ C ∧
      (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ (7 : ℝ) ^ (1 / 2 : ℝ) ∧ n.Coprime 7) ∧
      (s.map fun n : ℕ => (n : ZMod 7)⁻¹).sum = 3) ∧
    (∃ s : Multiset ℕ, s.card ≤ C ∧
      (∀ n ∈ s, 1 ≤ n ∧ (n : ℝ) ≤ (11 : ℝ) ^ (1 / 2 : ℝ) ∧ n.Coprime 11) ∧
      (s.map fun n : ℕ => (n : ZMod 11)⁻¹).sum = 8) := by
  obtain ⟨C, hC⟩ := boundedSumsOfSmallInverses_holds (1 / 2) (by norm_num)
  exact ⟨C, hC 7 (by decide) 3, hC 11 (by decide) 8⟩
