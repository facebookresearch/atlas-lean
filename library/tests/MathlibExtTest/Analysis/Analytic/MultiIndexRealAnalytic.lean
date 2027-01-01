/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.MultiIndexRealAnalytic

/-! # Tests for real analyticity by total-degree partial sums -/

open MathlibExt.Analysis.HausdorffMomentsWanted.Analysis (monomial)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- The finite box does not remove any multi-index of total degree at most `k`.
example {n : ℕ} (α : Fin n → ℕ) (k : ℕ) :
    α ∈ (Finset.Iic (fun _ : Fin n ↦ k)).filter (fun β ↦ ∑ i, β i ≤ k) ↔ ∑ i, α i ≤ k := by
  rw [Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h i
  exact (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

-- A nonzero constant needs the degree-zero term, including at the centre of the ball.
example {n : ℕ+} (Ω : TopologicalSpace.Opens (E n)) (a : ℝ) :
    Real.AnalyticOnByMonomials Ω (fun _ ↦ a) := by
  intro x₀
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ x₀.property
  refine ⟨fun α ↦ if α = 0 then a else 0, r, hr, h, fun x hx ↦ ?_⟩
  simp [ite_mul, monomial, Finset.mem_Iic]
