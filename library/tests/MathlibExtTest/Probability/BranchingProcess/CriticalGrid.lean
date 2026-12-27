/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.CriticalGrid
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # A quartic observable with a nonzero mesh error -/

open Filter Metric Real ProbabilityTheory
open scoped Topology

private noncomputable def cutoff : ContDiffBump (1 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
private noncomputable abbrev observable (x : ℝ) := cutoff x * x ^ 4

-- At mass one, the two neighboring samples see exactly the quartic, even for mesh size one.
-- At rate parameter two its limiting generator is 12, but the discrete generator is larger.
example :
    let G := fun (N : ℕ) (z : ℝ) ↦ (N : ℝ) ^ 2 * z *
      (observable (z + 1 / N) - 2 * observable z + observable (z - 1 / N))
    (∀ N : ℕ, 0 < N → G N 1 - iteratedDeriv 2 observable 1 = 2 / (N : ℝ) ^ 2) ∧
      Tendsto (fun N : ℕ ↦ ⨆ k : ℕ, let z := (k : ℝ) / N
        |G N z - z * iteratedDeriv 2 observable z|) atTop (𝓝 0) := by
  intro G
  have hder : iteratedDeriv 2 observable 1 = 12 := by
    have he : observable =ᶠ[𝓝 1] (fun x : ℝ ↦ x ^ 4) := by
      filter_upwards [cutoff.eventuallyEq_one] with x hx
      simp only [observable, hx, Pi.one_apply, one_mul]
    rw [EventuallyEq.iteratedDeriv_eq 2 he, iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  constructor
  · intro N hN
    let h := 1 / (N : ℝ)
    have hpos : 0 < h := by dsimp [h]; positivity
    have hle : h ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hN)
    have vals (x : ℝ) (hx : |x - 1| ≤ 1) : observable x = x ^ 4 := by
      rw [observable, cutoff.one_of_mem_closedBall (by simpa [Real.dist_eq, cutoff] using hx),
        one_mul]
    change (N : ℝ) ^ 2 * 1 * (observable (1 + h) - 2 * observable 1 + observable (1 - h)) - _ = _
    rw [vals _ (by simpa [abs_of_pos hpos] using hle), vals _ (by norm_num),
      vals _ (by simpa [abs_of_pos hpos] using hle), hder]
    dsimp only [h]; field_simp; ring
  · have h := critical_branching_grid_limit (by norm_num : (0 : ℝ) < 2)
      (f := observable) (cutoff.contDiff.mul (contDiff_id.pow 4)) cutoff.hasCompactSupport.mul_right
    convert h.2.1 using 1
    funext N; congr 1; funext k; dsimp [G]; ring_nf
