/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # The scalar comparison for a change of Bernoulli density -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

private theorem rpow_increment_mono {c θ : ℝ} (hc : 0 ≤ c) (hθ : 1 ≤ θ) :
    MonotoneOn (fun x : ℝ => (x + c) ^ θ - x ^ θ) (Set.Ici 0) := by
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (z + c) ^ θ - z ^ θ)
      (θ * (x + c) ^ (θ - 1) - θ * x ^ (θ - 1)) x := by
    simpa [Pi.sub_def] using (((hasDerivAt_id' x).add_const c).rpow_const (Or.inr hθ)).sub
      (Real.hasDerivAt_rpow_const (x := x) (Or.inr hθ))
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv]
  have hx₀ : 0 ≤ x := interior_subset hx
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx₀ (le_add_of_nonneg_right hc) (sub_nonneg.mpr hθ)) (by linarith))

/-- **Power comparison for an ordered Bernoulli mixture.** For $0\le b\le a$, $0\le p\le1$,
and real $\theta\ge1$, the mixture of $b^\theta,a^\theta$ with upper weight $p^\theta$
is at most the $\theta$-th power of the mixture with upper weight $p$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem bernoulli_mix_pow_le {p θ a b : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hθ : 1 ≤ θ)
    (hb : 0 ≤ b) (hab : b ≤ a) :
    (1 - p ^ θ) * b ^ θ + p ^ θ * a ^ θ ≤ ((1 - p) * b + p * a) ^ θ := by
  have h := rpow_increment_mono (mul_nonneg (sub_nonneg.mpr hp₁) hb) hθ
    (show p * b ∈ Set.Ici (0 : ℝ) from mul_nonneg hp₀ hb)
    (show p * a ∈ Set.Ici (0 : ℝ) from mul_nonneg hp₀ (hb.trans hab))
    (mul_le_mul_of_nonneg_left hab hp₀)
  dsimp only at h
  rw [show p * b + (1 - p) * b = b by ring, Real.mul_rpow hp₀ hb,
    Real.mul_rpow hp₀ (hb.trans hab), add_comm (p * a)] at h
  linarith

end MathlibExt.Probability.PercolationLocality
