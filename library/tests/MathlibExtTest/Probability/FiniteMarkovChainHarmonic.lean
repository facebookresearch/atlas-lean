/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteMarkovChainHarmonic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for harmonic vectors of finite irreducible chains

* The swap chain on two states is irreducible but not primitive: its square is the identity, so
  every power has a zero entry. Its harmonic vectors are still constant, so the theorem needs no
  aperiodicity.
* On the empty state space every matrix is row-stochastic and irreducible, and the theorem
  applies there too.
-/

open Matrix MathlibExt.Probability.FiniteMarkovChainHarmonic

namespace MathlibExtTest.Probability.FiniteMarkovChainHarmonic

private def swapChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem swapChain_nonneg (i j : Fin 2) : 0 ≤ swapChain i j := by
  fin_cases i <;> fin_cases j <;> norm_num [swapChain]

private theorem swapChain_mem : swapChain ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.2 ⟨swapChain_nonneg, fun i => ?_⟩
  fin_cases i <;> norm_num [swapChain, Fin.sum_univ_two]

private theorem swapChain_sq : swapChain ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swapChain, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The swap chain is irreducible: each state reaches the other in one step and itself in two. -/
private theorem swapChain_isIrreducible : swapChain.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos swapChain_nonneg]
  intro i j
  by_cases h : i = j
  · subst h
    exact ⟨2, two_pos, by rw [swapChain_sq]; simp⟩
  · refine ⟨1, one_pos, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [swapChain]

/-- The swap chain is not primitive: every power of it has a zero entry. -/
example : ¬ swapChain.IsPrimitive := by
  rintro ⟨-, k, -, hk⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := hk 0 1
    rw [pow_mul, swapChain_sq, one_pow] at h
    simp at h
  · have h := hk 0 0
    rw [pow_succ, pow_mul, swapChain_sq, one_pow, one_mul] at h
    simp [swapChain] at h

/-- Harmonic vectors of the swap chain are constant. -/
example (f : Fin 2 → ℝ) (hf : swapChain *ᵥ f = f) : ∃ c : ℝ, ∀ x, f x = c :=
  exists_const_of_mulVec_eq_self swapChain swapChain_mem swapChain_isIrreducible f hf

/-- On the empty state space the hypotheses hold for every matrix and vector. -/
example (P : Matrix (Fin 0) (Fin 0) ℝ) (f : Fin 0 → ℝ) : ∃ c : ℝ, ∀ x, f x = c :=
  exists_const_of_mulVec_eq_self P
    (mem_rowStochastic_iff_sum.2 ⟨fun i => i.elim0, fun i => i.elim0⟩)
    ⟨fun i => i.elim0, fun i => i.elim0⟩ f (funext fun i => i.elim0)

end MathlibExtTest.Probability.FiniteMarkovChainHarmonic
