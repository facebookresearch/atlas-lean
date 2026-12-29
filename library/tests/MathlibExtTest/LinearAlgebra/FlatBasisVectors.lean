/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FlatBasisVectors
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-! # Tests for standard basis vectors in the flats of `ι → K` -/

namespace MathlibExtTest.LinearAlgebra.FlatBasisVectors

open AffineFlat Finset Module

open scoped Classical in
-- The flat `e_0 + {0}` of `ℚ ^ 2` holds exactly one standard basis vector, `e_0`.
example : (univ.filter fun k : Fin 2 =>
    Pi.single k (1 : ℚ) - Pi.single 0 1 ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ))).card = 1 := by
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext k
  simp [sub_eq_zero, Pi.single_left_inj (one_ne_zero (α := ℚ))]

open scoped Classical in
-- A one-point flat holds at most one standard basis vector.
example (γ : Fin 3 → ℚ) :
    (univ.filter fun k => Pi.single k (1 : ℚ) - γ ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ))).card ≤ 1 := by
  simpa using card_single_sub_mem_le (⊥ : Submodule ℚ (Fin 3 → ℚ)) γ

open scoped Classical in
-- The whole space `ℚ ^ 3` holds its three standard basis vectors.
example (γ : Fin 3 → ℚ) :
    (univ.filter fun k => Pi.single k (1 : ℚ) - γ ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ))).card = 3 := by
  simp

open scoped Classical in
-- For the whole space `ℚ ^ 3`, the bound is `3 + 1`.
example (γ : Fin 3 → ℚ) :
    (univ.filter fun k => Pi.single k (1 : ℚ) - γ ∈ (⊤ : Submodule ℚ (Fin 3 → ℚ))).card ≤ 4 := by
  have h := card_single_sub_mem_le (⊤ : Submodule ℚ (Fin 3 → ℚ)) γ
  rw [finrank_top, Module.finrank_fin_fun] at h
  exact h

open scoped Classical in
-- No two distinct standard basis vectors of `ℚ ^ 3` differ by an element of the zero subspace.
example : (univ.filter fun p : Fin 3 × Fin 3 =>
    p.1 < p.2 ∧ Pi.single p.1 (1 : ℚ) - Pi.single p.2 1 ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ))).card
      = 0 := by
  have h := card_pairs_sub_mem_le (⊥ : Submodule ℚ (Fin 3 → ℚ))
  rw [finrank_bot] at h
  convert Nat.le_zero.mp (h.trans (by decide))

open scoped Classical in
-- In the whole space `ℚ ^ 2`, the one pair `0 < 1` is counted.
example : (univ.filter fun p : Fin 2 × Fin 2 =>
    p.1 < p.2 ∧ Pi.single p.1 (1 : ℚ) - Pi.single p.2 1 ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ))).card
      = 1 := by
  rw [card_eq_one]
  refine ⟨(0, 1), ?_⟩
  ext ⟨a, b⟩
  simp only [mem_filter, mem_univ, true_and, Submodule.mem_top, and_true, mem_singleton,
    Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

end MathlibExtTest.LinearAlgebra.FlatBasisVectors
