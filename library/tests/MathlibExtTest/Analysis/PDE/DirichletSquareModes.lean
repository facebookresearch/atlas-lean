/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.DirichletSquareModes

namespace MathlibExtTest.Analysis.PDE.DirichletSquareModes

open DirichletLaplacian

/-! ### Sine modes as eigenfunctions -/

-- The first mode `sin x sin y` is an eigenfunction for `1 + 1 = 2`.
example : squareMode 1 1 ∈ eigenspace openSquare 2 := by
  have h := squareMode_mem_eigenspace 1 1
  norm_num at h
  exact h

-- The modes `u₂₁` and `u₁₂` are eigenfunctions for `4 + 1 = 5`, and so is every combination of
-- them.
example (a b : ℝ) : a • squareMode 2 1 + b • squareMode 1 2 ∈ eigenspace openSquare 5 := by
  have h1 := squareMode_mem_eigenspace 2 1
  have h2 := squareMode_mem_eigenspace 1 2
  norm_num at h1 h2
  exact add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)

-- A zero index gives the zero function.
example (q : ℕ) : squareMode 0 q = 0 := by
  funext x
  simp [squareMode]

/-! ### Values of a sine mode -/

-- At the center of the square, `u₁₁ = sin (π / 2) sin (π / 2) = 1`.
example : squareMode 1 1 !₂[Real.pi / 2, Real.pi / 2] = 1 := by
  have h : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [squareMode, Set.indicator_of_mem (show (!₂[Real.pi / 2, Real.pi / 2] :
    EuclideanSpace ℝ (Fin 2)) ∈ openSquare from ⟨by simpa using h, by simpa using h⟩)]
  simp

-- On the boundary of the square and outside it, every mode vanishes.
example (p q : ℕ) : squareMode p q !₂[Real.pi, 1] = 0 := by
  refine Set.indicator_of_notMem (fun h => ?_) _
  have h0 : (!₂[Real.pi, 1] : EuclideanSpace ℝ (Fin 2)) 0 ∈ Set.Ioo 0 Real.pi := h.1
  simp at h0

example (p q : ℕ) : squareMode p q !₂[-1, 1] = 0 := by
  refine Set.indicator_of_notMem (fun h => ?_) _
  have h0 : (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) 0 ∈ Set.Ioo 0 Real.pi := h.1
  simp at h0
  linarith

/-! ### The level `50` -/

-- The three modes for `50` are distinct functions.
example : squareMode 1 7 ≠ squareMode 7 1 := by
  intro h
  have := linearIndependent_squareMode_fifty.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  exact this (by simpa using h)

-- The eigenspace for `50` is not the zero space.
example : eigenspace openSquare 50 ≠ ⊥ := by
  intro h
  have := three_le_rank_eigenspace_fifty
  rw [h, rank_bot] at this
  norm_num at this

/-! ### Counting ordered representations -/

-- Below `50` the bound two is attained: `25 = 3² + 4² = 4² + 3²`.
example : {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = 25} = {(3, 4), (4, 3)} := by
  ext ⟨p, q⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hq, h⟩
    have hp5 : p ≤ 5 := by nlinarith
    have hq5 : q ≤ 5 := by nlinarith
    interval_cases p <;> interval_cases q <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

example : {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = 45}.ncard ≤ 2 :=
  ncard_setOf_sq_add_sq_le_two (by norm_num)

-- The hypothesis `n < 50` cannot be dropped: `50` has three ordered representations.
example : ¬ {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = 50}.ncard ≤ 2 := by
  rw [ncard_setOf_sq_add_sq_eq_fifty]
  norm_num

end MathlibExtTest.Analysis.PDE.DirichletSquareModes
