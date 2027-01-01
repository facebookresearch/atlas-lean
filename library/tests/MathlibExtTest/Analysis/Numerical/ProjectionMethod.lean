/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.ProjectionMethod

/-!
# Tests for projection methods

An oblique method in `ℝ²`: `A = I`, `b = (3, 4)`, `x₀ = 0`, `K = span{(1, 0)}` and
`L = span{(1, 1)}`. Its approximate solution is `(7, 0)`, since `(3 - 7, 4)` is orthogonal to
`(1, 1)`, while `(3, 0)`, the orthogonal projection's answer for `L = K`, is not. A method with
`L = K` is orthogonal and not oblique.
-/

public section

open Matrix MathlibExt.Analysis.Numerical

/-- The search direction `(1, 0)`. -/
def e₁ : Fin 2 → ℝ := ![1, 0]

/-- The constraint direction `(1, 1)`. -/
def e₁₂ : Fin 2 → ℝ := ![1, 1]

theorem e₁₂_not_mem : e₁₂ ∉ Submodule.span ℝ {e₁} := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have := congrFun hc 1
  simp [e₁, e₁₂] at this

/-- The oblique method onto `span{(1, 0)}` orthogonally to `span{(1, 1)}`. -/
noncomputable def oblique : ProjectionMethod 2 where
  A := 1
  b := ![3, 4]
  x₀ := 0
  K := Submodule.span ℝ {e₁}
  L := Submodule.span ℝ {e₁₂}
  finrank_eq := by
    rw [finrank_span_singleton (by simp [e₁]), finrank_span_singleton (by simp [e₁₂])]

/-- The method is oblique. -/
example : oblique.IsOblique := by
  intro h
  have hmem : e₁₂ ∈ oblique.L := Submodule.subset_span rfl
  rw [h] at hmem
  exact e₁₂_not_mem hmem

/-- `(7, 0)` is an approximate solution of the oblique method. -/
example : oblique.A.IsPetrovGalerkinApproximation oblique.b oblique.x₀ oblique.K oblique.L
    ![7, 0] := by
  refine ⟨Submodule.mem_span_singleton.2 ⟨7, ?_⟩, fun w hw => ?_⟩
  · ext i
    fin_cases i <;> simp [oblique, e₁]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [oblique, e₁₂, dotProduct, Fin.sum_univ_two]
    norm_num

/-- `(3, 0)` is not an approximate solution of the oblique method. -/
example : ¬ oblique.A.IsPetrovGalerkinApproximation oblique.b oblique.x₀ oblique.K oblique.L
    ![3, 0] := by
  rintro ⟨_, h⟩
  have := h e₁₂ (Submodule.subset_span rfl)
  simp [oblique, e₁₂, dotProduct, Fin.sum_univ_two] at this

/-- A projection method with `L = K` is orthogonal and not oblique. -/
example (K : Submodule ℝ (Fin 2 → ℝ)) :
    let P : ProjectionMethod 2 := ⟨1, 0, 0, K, K, rfl⟩
    P.IsOrthogonal ∧ ¬ P.IsOblique :=
  ⟨rfl, fun h => h rfl⟩
