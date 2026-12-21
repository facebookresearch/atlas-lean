/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.Logistic
import Domains.Biology.PatternFormation.AttractionRepulsionInverse
import Mathlib.Tactic.NormNum

/-! Checks of the derivative normalization and of incompatible smooth nonnegative initial data. -/

@[expose] public section

open Filter Set AttractionRepulsion
open scoped Topology

-- The mixed monomial u v with u = v = s contributes two, not one.
example : iteratedDeriv 2 (fun s : ℝ => s * s) 0 = 2 := by
  simpa using secondVariation_mixedKinetics 0 1 0 1 1

-- At zero density the second derivative is -2μ, so it isolates μ independently of r.
example (r μ : ℝ) : iteratedDeriv 2 (fun s : ℝ => r * s - μ * s ^ 2) 0 = -2 * μ := by
  have h := iteratedDeriv_logisticReaction r μ (u := id) (e := 0) (n := 2) contDiffAt_id
  norm_num [Finset.sum_range_succ, iteratedDeriv_id, Nat.choose] at h
  simpa [mul_comm] using h

-- Positive growth and competition are both determined by a genuine nonconstant logistic trace.
open MathlibExt.Biology.Dynamics.Logistic in
example {r μ : ℝ} (hd : ∀ t ∈ Ioo (0 : ℝ) 3, HasDerivAt (logistic 1 2 1)
    (r * logistic 1 2 1 t - μ * logistic 1 2 1 t ^ 2) t) : r = 1 ∧ μ = 1 / 2 := by
  have hm : StrictMono (logistic 1 2 1) := strictMono_logistic (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h₀ : logistic 1 2 1 0 = 1 := logistic_zero _ (by norm_num)
  have hp {t : ℝ} (ht : 0 < t) : 0 < logistic 1 2 1 t := by linarith [hm ht]
  apply growthRates_eq_of_homogeneousTrace (s := 1) (t := 2) hd _ (fun _ _ => rfl)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (hp (by norm_num)).ne' (hp (by norm_num)).ne' (hm (show (1 : ℝ) < 2 by norm_num)).ne
  intro t _
  have hden := logistic_denom_pos (r := (1 : ℝ)) (t := t) (show (0 : ℝ) < 2 by norm_num)
    (show (0 : ℝ) < 1 by norm_num) (Or.inr (by norm_num))
  exact (hasDerivAt_logistic (by norm_num) hden.ne').congr_deriv (by ring)

-- At a single interior point, zero initial population and a locally constant unit signal
-- are already incompatible with the elliptic equation Δv + u - v = 0.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : ℝ → E → ℝ} (x : E) (hf : u 0 x = 0) (hg : v 0 =ᶠ[𝓝 x] fun _ => 1)
    (hu : Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (u 0 x)))
    (hv : Tendsto (fun t => v t x) (𝓝[>] 0) (𝓝 (v 0 x)))
    (hΔ : Tendsto (fun t => Laplacian.laplacian (v t) x) (𝓝[>] 0)
      (𝓝 (Laplacian.laplacian (v 0) x))) :
    ¬ ∀ t ∈ Ioo (0 : ℝ) 1, Laplacian.laplacian (v t) x + u t x - v t x = 0 := by
  intro heq
  have hc := elliptic_initial_compatibility (α := 1) (β := 1) zero_lt_one x hu hv hΔ
    (by simpa using heq)
  have hz := (InnerProductSpace.laplacian_congr_nhds hg).eq_of_nhds
  rw [InnerProductSpace.laplacian_const] at hz
  norm_num [hf, hg.eq_of_nhds, hz] at hc
