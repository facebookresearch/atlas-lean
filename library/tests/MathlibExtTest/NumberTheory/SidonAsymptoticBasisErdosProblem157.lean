/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SidonAsymptoticBasisErdosProblem157
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for the Sidon basis of order three -/

open MathlibExt.NumberTheory.SidonAsymptoticBasisErdosProblem157Wanted Filter

-- The same infinite set covers a full tail by triples and has no nonconstant
-- three-term arithmetic progression, since diagonal pairs count in the Sidon condition.
example : ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = b + b → a = b) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x + y + z = n := by
  obtain ⟨A, hA, hs, hb⟩ := sidonAsymptoticBasisOfOrderThree_holds
  refine ⟨A, hA, fun a ha b hb' c hc e => ?_, ?_⟩
  · exact (hs a ha c hc b hb' b hb' e).elim And.left And.left
  · rw [Set.isAsymptoticAddBasisOfOrder_iff_sum, Nat.cofinite_eq_atTop, eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨f, hf, e⟩ := hN n hn
    exact ⟨_, hf 0, _, hf 1, _, hf 2, by rwa [Fin.sum_univ_three] at e⟩
