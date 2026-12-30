/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingOptimalBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for optimal and degenerate bases of a standard-form linear program

* The program of maximizing $\phi$ subject to $\phi \le 1$ and $0 \cdot \phi \le 0$, in standard
  form with $\phi = \phi^+ - \phi^-$ and two slacks, has an optimal feasible basis; its optimum
  $(1, 0, 0, 0)$ has a zero basic entry, yet only one set of basic columns gives it.
* For the $1 \times 2$ system $x_1 + x_2 = 0$, exchanging the column of the basis $\{x_1\}$, whose
  basic entry is zero, for the other column keeps the basic solution $0$.
-/

namespace MathlibExtTest.Analysis.Convex.LinearProgrammingOptimalBasis

open Matrix MathlibExt.Analysis.Convex.LPSimplex

/-- The constraints $\phi^+ - \phi^- + s_1 = 1$ and $s_2 = 0$. -/
private noncomputable def A₀ : Matrix (Fin 2) (Fin 4) ℝ := !![1, -1, 1, 0; 0, 0, 0, 1]

/-- The right-hand side $(1, 0)$. -/
local notation "b₀" => (![1, 0] : Fin 2 → ℝ)

private noncomputable def c₀ : Fin 4 → ℝ := ![1, -1, 0, 0]

/-- The basis of the columns $\phi^+$ and $s_2$. -/
private def B₀ : Fin 2 ↪ Fin 4 := ⟨![0, 3], by decide⟩

-- The page's example: a zero basic entry, and a unique set of basic columns.
private theorem zeroEntryUniqueBasis :
    (A₀.submatrix id B₀)⁻¹ *ᵥ b₀ = ![1, 0] ∧
    ∀ B' : Fin 2 ↪ Fin 4, IsUnit (A₀.submatrix id B').det →
      Function.extend B' ((A₀.submatrix id B')⁻¹ *ᵥ b₀) 0 = ![1, 0, 0, 0] →
      Finset.univ.map B' = Finset.univ.map B₀ := by
  have hM : A₀.submatrix id B₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, B₀]
  refine ⟨by rw [hM, inv_one, one_mulVec], fun B' hB' heq ↦ ?_⟩
  have h0 : ∃ r, B' r = 0 := by
    by_contra h
    have := congrFun heq 0
    rw [Function.extend_apply' _ _ _ h] at this
    norm_num at this
  have h3 : ∃ r, B' r = 3 := by
    by_contra h
    push Not at h
    have hrow : ∀ s, (A₀.submatrix id B') 1 s = 0 := by
      intro s
      have hs := h s
      simp only [submatrix_apply, id]
      generalize B' s = k at hs
      fin_cases k <;> simp_all [A₀]
    rw [det_eq_zero_of_row_eq_zero 1 hrow] at hB'
    exact not_isUnit_zero hB'
  have hsub : ({0, 3} : Finset (Fin 4)) ⊆ Finset.univ.map B' := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · obtain ⟨r, hr⟩ := h0
      exact Finset.mem_map.2 ⟨r, Finset.mem_univ _, hr⟩
    · obtain ⟨r, hr⟩ := h3
      exact Finset.mem_map.2 ⟨r, Finset.mem_univ _, hr⟩
  have hB₀ : Finset.univ.map B₀ = {0, 3} := by decide
  rw [hB₀]
  exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm

private theorem rank_A₀ : A₀.rank = 2 := by
  let P : Matrix (Fin 4) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0; 0, 1]
  have hP : A₀ * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, P]
  refine le_antisymm (rank_le_height A₀) ?_
  have h := rank_mul_le_left A₀ P
  rwa [hP, rank_one, Fintype.card_fin] at h

-- The example program is feasible and bounded, so it has an optimal feasible basis.
private theorem exampleOptimalBasis :
    ∃ B : Fin 2 ↪ Fin 4, IsUnit (A₀.submatrix id B).det ∧ 0 ≤ (A₀.submatrix id B)⁻¹ *ᵥ b₀ ∧
      IsMaxOn (fun x ↦ c₀ ⬝ᵥ x) {x | A₀ *ᵥ x = b₀ ∧ 0 ≤ x}
        (Function.extend B ((A₀.submatrix id B)⁻¹ *ᵥ b₀) 0) := by
  refine exists_feasible_basis_isMaxOn A₀ b₀ c₀ rank_A₀ ⟨![1, 0, 0, 0], ?_, ?_⟩ ⟨1, ?_⟩
  · ext i
    fin_cases i <;> simp [A₀, mulVec, dotProduct, Fin.sum_univ_four]
  · intro k
    fin_cases k <;> simp
  · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    have h := congrFun hx 0
    simp only [A₀, mulVec, dotProduct, Fin.sum_univ_four] at h
    simp only [c₀, dotProduct, Fin.sum_univ_four]
    have h2 : 0 ≤ x 2 := hx0 2
    norm_num at h ⊢
    linarith

/-- The system $x_1 + x_2 = 0$. -/
local notation "A₁" => (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)

/-- The basis $\{x_1\}$. -/
private def B₁ : Fin 1 ↪ Fin 2 := ⟨![0], by decide⟩

-- A zero basic entry and a column outside the basis give a second basis with the same
-- basic solution.
private theorem exchangeExample :
    IsUnit ((A₁).submatrix id (B₁.setValue 0 1)).det ∧
      Finset.univ.map (B₁.setValue 0 1) ≠ Finset.univ.map B₁ ∧
      Function.extend (B₁.setValue 0 1) (((A₁).submatrix id (B₁.setValue 0 1))⁻¹ *ᵥ 0) 0 =
        Function.extend B₁ (((A₁).submatrix id B₁)⁻¹ *ᵥ 0) 0 := by
  have hB : IsUnit ((A₁).submatrix id B₁).det := by
    simp [B₁, det_unique]
  refine (degenerate_basis_exchange A₁ 0 B₁ hB).2 0 (by simp) 1 (by decide) ?_
  have hempty : (fun r ↦ (A₁).col (B₁ r)) '' {r : Fin 1 | r ≠ 0} = ∅ := by
    ext v
    simp [Fin.eq_zero]
  rw [hempty, Submodule.span_empty, Submodule.mem_bot]
  intro h
  have := congrFun h 0
  simp [Matrix.col] at this

end MathlibExtTest.Analysis.Convex.LinearProgrammingOptimalBasis
