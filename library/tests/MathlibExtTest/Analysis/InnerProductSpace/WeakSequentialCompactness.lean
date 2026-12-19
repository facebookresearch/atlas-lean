/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter Topology

-- In real `ℓ²`, a subsequence of the unit vectors has convergent inner products with each vector.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : lp (fun _ : ℕ ↦ ℝ) 2, ‖z‖ ≤ 1 ∧
    ∀ y, Tendsto (fun j ↦ inner ℝ (lp.single 2 (φ j) (1 : ℝ)) y) atTop (𝓝 (inner ℝ z y)) :=
  WeakSequentialCompactness.exists_subseq_tendsto_inner (𝕜 := ℝ)
    (fun n ↦ lp.single 2 n (1 : ℝ)) fun n ↦ by
      rw [lp.norm_single (by norm_num), norm_one]

-- A bounded sequence in a complex Hilbert space, rescaled into the closed unit ball.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) {C : ℝ} (hC : 0 < C) (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : H, ‖z‖ ≤ 1 ∧
      ∀ y, Tendsto (fun j ↦ inner ℂ ((C : ℂ)⁻¹ • x (φ j)) y) atTop (𝓝 (inner ℂ z y)) :=
  WeakSequentialCompactness.exists_subseq_tendsto_inner (fun n ↦ (C : ℂ)⁻¹ • x n) fun n ↦ by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le, inv_mul_le_iff₀ hC,
      mul_one]
    exact hx n

-- The shared real extraction for complete uniformly convex spaces, applied in real `ℓ²`.
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted in
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : lp (fun _ : ℕ ↦ ℝ) 2,
    ∀ f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      Tendsto (fun j ↦ f (lp.single 2 (φ j) (1 : ℝ))) atTop (𝓝 (f z)) :=
  exists_subseq_tendsto_real_dual_of_norm_le (x := fun n ↦ lp.single 2 n (1 : ℝ)) (M := 1)
    fun n ↦ by
      rw [lp.norm_single (by norm_num), norm_one]
