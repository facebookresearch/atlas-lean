/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.RichardsonIteration
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the convergence of Richardson's iteration

For `A = diag(1, 3)`, the eigenvalues are `1` and `3`, so the iteration converges exactly for
`0 < α < 2 / 3`, the best weight is `α = 1 / 2`, and its spectral radius is `1 / 2`. In
particular the weight `α = 1` gives an iteration that fails to converge for some right-hand side
and starting vector. For `A = diag(-1, 1)`, whose eigenvalues have both signs, the spectral radius
exceeds one for every `α > 0`.
-/

open Filter Topology Matrix
open scoped ENNReal

namespace RichardsonIterationTests

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]

private lemma spectrum_A : spectrum ℂ (A.map Complex.ofReal) = {1, 3} := by
  have : A.map Complex.ofReal = diagonal ![(1 : ℂ), 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  rw [this, spectrum_diagonal]
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma hyps : ((1 : ℝ) : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
    ((3 : ℝ) : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
    ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.im = 0 ∧ (1 : ℝ) ≤ μ.re ∧ μ.re ≤ 3 := by
  rw [spectrum_A]
  refine ⟨by simp, by simp, ?_⟩
  rintro μ (rfl | rfl) <;> norm_num

/-- The best weight `1 / 2` gives spectral radius `1 / 2`. -/
example : spectralRadius ℂ ((1 - (1 / 2 : ℝ) • A).map Complex.ofReal) = ENNReal.ofReal (1 / 2) := by
  obtain ⟨h1, h3, hr⟩ := hyps
  obtain ⟨-, -, hopt, -⟩ := richardson_iteration_converges A 1 3 h1 h3 hr
  obtain ⟨-, -, hval⟩ := hopt one_pos
  norm_num at hval ⊢
  exact hval

/-- With the weight `1`, which is not below `2 / 3`, the iteration does not converge for every
right-hand side and starting vector. -/
example : ¬ ∀ b x₀ : Fin 2 → ℝ, ∃ l,
    Tendsto (fun k : ℕ => (fun x => x + (1 : ℝ) • (b - A *ᵥ x))^[k] x₀) atTop (𝓝 l) := by
  obtain ⟨h1, h3, hr⟩ := hyps
  obtain ⟨hconv, -, -, -⟩ := richardson_iteration_converges A 1 3 h1 h3 hr
  rw [hconv one_pos 1 one_pos]
  norm_num

private noncomputable def A' : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]

/-- With eigenvalues of both signs, the spectral radius exceeds one for every `α > 0`. -/
example (α : ℝ) (hα : 0 < α) : 1 < spectralRadius ℂ ((1 - α • A').map Complex.ofReal) := by
  have hspec : spectrum ℂ (A'.map Complex.ofReal) = {-1, 1} := by
    have : A'.map Complex.ofReal = diagonal ![(-1 : ℂ), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A']
    rw [this, spectrum_diagonal]
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  obtain ⟨-, -, -, hneg⟩ := richardson_iteration_converges A' (-1) 1
    (by rw [hspec]; simp) (by rw [hspec]; simp)
    (by rw [hspec]; rintro μ (rfl | rfl) <;> norm_num)
  exact hneg (by norm_num) one_pos α hα

end RichardsonIterationTests
