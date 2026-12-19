/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Analysis.WignerSemicircle
import MathlibExt.Probability.WignerSemicircle.WalkBounds
import MathlibExt.Probability.WignerSemicircle.WalkCatalan

open MathlibExt.Probability.WignerSemicircle
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

-- The closed walk `0 → 1 → 0 → 2 → 0` traverses the edges `{0, 1}` and `{0, 2}`, each twice,
-- and visits three vertices: the extremal case of the vertex bound `2 · 3 = 4 + 2`.
example : walkEdges (![0, 1, 0, 2] : Fin 4 → ℕ) = {(0, 1), (0, 2)} := by
  decide +kernel

example : edgeMult (![0, 1, 0, 2] : Fin 4 → ℕ) (0, 2) = 2 := by
  decide +kernel

example : 2 * (walkVertices (![0, 1, 0, 2] : Fin 4 → ℕ)).card = 4 + 2 := by
  decide +kernel

-- A step from a vertex to itself is a loop, written `(v, v)`.
example : walkEdge (![3, 3] : Fin 2 → ℕ) 0 = (3, 3) := by
  decide +kernel

-- On three labels, the tree-type closed walks of length 2 are the 6 walks `a → b → a`, `a ≠ b`.
example : (Finset.univ.filter fun w : Fin (2 * 1) → Fin 3 =>
      (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ∧
        (walkVertices (fun t => (w t : ℕ))).card = 1 + 1).card = 6 := by
  rw [card_filter_treeWalks one_pos]
  simp [catalan_one, Nat.descFactorial]

-- For `k = 0` the only walk is the empty one, so the trace moment is `n⁻¹` rather than the
-- semicircle moment `1`: this is why the moment statements assume `0 < k`.
example {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    traceMoment X n 0 ω = (n : ℝ)⁻¹ := by
  simp [traceMoment]

-- The empirical spectral measure of a Wigner matrix is a probability measure, via the instance.
example {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalSpectralMeasureHerm (wignerMatrix_isHermitian X (n + 1) ω) Set.univ = 1 :=
  measure_univ

-- The semicircle law applied to the bounded continuous test function `cos`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hint : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∫ x, Real.cos x ∂(empiricalSpectralMeasureHerm
        (wignerMatrix_isHermitian X (n + 1) ω)).map (fun x : ℝ => x / Real.sqrt (n + 1 : ℕ)))
      atTop (𝓝 (∫ x, Real.cos x ∂semicircleLaw)) := by
  filter_upwards [wigner_semicircle μ X hmeas hindep hiid hint hsq hmean hvar] with ω hω
  exact hω Real.cos Real.continuous_cos
    ⟨1, fun x => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one x)⟩
