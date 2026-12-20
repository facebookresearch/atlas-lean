/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.TropicalWasserstein
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
import all MathlibExt.MeasureTheory.OptimalTransport.TropicalWasserstein

public section

/-!
# Tests for projection and embedding tropical Wasserstein distances

A tropical distance on `ℝ³/ℝ𝟏` is computed, the class of the constant vector `(3, 3)` in
`ℝ²/ℝ𝟏` is checked to be `0`, `ℝ³/ℝ𝟏` is checked to be a standard Borel space, and the `2 × 3`
tropical matrix `M₀` with rows `(0, 0, -∞)` and `(-∞, -∞, 0)` is checked to be a simple
projection that sends `(1, 2, 3)` to `(2, 3)`. The matrix `N₀` with rows `(0, -∞, -∞)` and
`(0, -∞, -∞)` is checked not to be a simple projection. The main theorem is then specialised to
`M₀`, to `N₀`, and to the tori `ℝ²/ℝ𝟏` and `ℝ³/ℝ𝟏`.
-/

open MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.TropicalWasserstein

namespace MathlibExtTest.MeasureTheory.OptimalTransport.TropicalWasserstein

/-- The tropical distance from the class of `(2, 0, 1)` to `0` in `ℝ³/ℝ𝟏` is `2`. -/
example : dist (TropicalTorus.mk ![2, 0, 1]) (0 : TropicalTorus 3) = 2 := by
  rw [dist_zero_right, TropicalTorus.norm_mk_eq_tropicalNorm]
  refine le_antisymm (tropicalNorm_le (by norm_num) fun i j => ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num
  · simpa using sub_le_tropicalNorm ![(2 : ℝ), 0, 1] 0 1

/-- The constant vector `(3, 3)` has class `0` in `ℝ²/ℝ𝟏`. -/
example : (TropicalTorus.mk ![3, 3] : TropicalTorus 2) = 0 :=
  TropicalTorus.mk_eq_zero_iff.2 (Submodule.mem_span_singleton.2 ⟨3, by
    funext i
    fin_cases i <;> simp⟩)

/-- The torus `ℝ³/ℝ𝟏` is a standard Borel space. -/
example : StandardBorelSpace (TropicalTorus 3) := inferInstance

/-- The tropical matrix with rows `(0, 0, -∞)` and `(-∞, -∞, 0)`. -/
noncomputable def M₀ : TropicalMatrix 2 3 where
  entry := !![0, 0, ⊥; ⊥, ⊥, 0]
  exists_ne_bot i := by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩

theorem M₀_isSimpleProjection : M₀.IsSimpleProjection := by
  refine ⟨by norm_num, fun j i i' hi hi' => ?_⟩
  fin_cases j <;> fin_cases i <;> fin_cases i' <;> simp_all [M₀]

/-- `M₀` sends `(1, 2, 3)` to `(2, 3)`. -/
example : M₀.mulVec ![1, 2, 3] = ![2, 3] := by
  funext i
  apply le_antisymm
  · obtain ⟨j, a, ha, h⟩ := M₀.exists_mulVec_eq ![1, 2, 3] i
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [M₀] at ha ⊢ <;> subst ha <;> norm_num
  · fin_cases i
    · have := M₀.le_mulVec (x := ![1, 2, 3]) (i := 0) (j := 1) (a := 0) (by simp [M₀])
      simpa using this
    · have := M₀.le_mulVec (x := ![1, 2, 3]) (i := 1) (j := 2) (a := 0) (by simp [M₀])
      simpa using this

/-- The tropical matrix with rows `(0, -∞, -∞)` and `(0, -∞, -∞)`. -/
noncomputable def N₀ : TropicalMatrix 2 3 where
  entry := !![0, ⊥, ⊥; 0, ⊥, ⊥]
  exists_ne_bot i := ⟨0, by fin_cases i <;> simp⟩

/-- `N₀`, whose first column has two real entries, is not a simple projection. -/
example : ¬ N₀.IsSimpleProjection := fun h => by
  have := h.2 0 0 1 (by simp [N₀]) (by simp [N₀])
  exact absurd this (by decide)

/-- The map of `M₀` does not increase the tropical distance. -/
example (x y : TropicalTorus 3) : dist (M₀.toTorus x) (M₀.toTorus y) ≤ dist x y :=
  (projection_embedding_tropicalWasserstein.{0} 2 3).1 M₀ x y

/-- Every maximal cell of every fibre of `M₀` has dimension `1`. -/
example (y : TropicalTorus 2) (S : Fin 3 → Finset (Fin 2)) (h : M₀.IsMaximalFibreCell y S) :
    Module.finrank ℝ (vectorSpan ℝ (M₀.fibreCell y S)) = 1 :=
  ((projection_embedding_tropicalWasserstein.{0} 2 3).2.2.2.1 (by norm_num) (by norm_num) M₀).1
    M₀_isSimpleProjection y S h

/-- Some fibre of `N₀` has a maximal cell whose dimension is not `1`. -/
example : ∃ (y : TropicalTorus 2) (S : Fin 3 → Finset (Fin 2)), N₀.IsMaximalFibreCell y S ∧
    Module.finrank ℝ (vectorSpan ℝ (N₀.fibreCell y S)) ≠ 1 := by
  by_contra h
  push Not at h
  have := ((projection_embedding_tropicalWasserstein.{0} 2 3).2.2.2.1 (by norm_num) (by norm_num)
    N₀).2 h
  have h01 := this.2 0 0 1 (by simp [N₀]) (by simp [N₀])
  exact absurd h01 (by decide)

/-- `W⁻_2 = W⁺_2` between `ℝ²/ℝ𝟏` and `ℝ³/ℝ𝟏`. -/
example (μ : ProbabilityMeasure (TropicalTorus 2)) (ν : ProbabilityMeasure (TropicalTorus 3)) :
    projectionWasserstein 2 μ ν = embeddingWasserstein 2 μ ν :=
  (projection_embedding_tropicalWasserstein.{0} 2 3).2.2.2.2.1 2 (by norm_num) μ ν

/-- For every probability measure `ν` on `ℝ³/ℝ𝟏`, `W⁻_1(M₀_*ν, ν) = 0`. -/
example (ν : ProbabilityMeasure (TropicalTorus 3)) :
    projectionWasserstein 1 (ν.map M₀.toTorus) ν = 0 :=
  (projection_embedding_tropicalWasserstein.{0} 2 3).2.2.2.2.2.2.2.2 1 one_pos M₀
    M₀_isSimpleProjection _ ν rfl

end MathlibExtTest.MeasureTheory.OptimalTransport.TropicalWasserstein
