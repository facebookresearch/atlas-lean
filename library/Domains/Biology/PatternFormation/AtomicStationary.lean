/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Atomic stationary solutions for density-suppressed motility

A point mass contributes its own weight times `W 0` to the sensed density. Once this
contribution reaches the cutoff, the diffusivity vanishes at that point.
-/

public section

namespace Domains.Biology.PatternFormation

open MeasureTheory Laplacian

variable {ι : Type*} [Fintype ι] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A finite atomic probability measure is stationary for diffusion with coefficient
`G(W ∗ ρ)² / 2` if the kernel `W` is nonnegative, `G` vanishes at and above `s₀`, and
each mass times `W 0` exceeds `s₀`. The atoms need not be distinct. No regularity of
`W` or `G` is required. Both the spatial and the space-time test identities hold. For
the latter it suffices that the time slices are absolutely continuous and vanish at the
terminal time, as they do for smooth tests compactly supported before that time.

Source: M. Burger, J. Haškovec, M.-T. Wolfram, "Individual based and mean-field modeling
of direct aggregation", *Physica D* (2013), Section 4: the mean-field equation (4.1),
the assumptions following (4.2), Definition 2 (very weak formulation (4.7)); Section 4.3
(Stationary solutions), <https://doi.org/10.1016/j.physd.2012.11.003>, PMCID: PMC4047626
(not read; unverified) -/
theorem atomic_stationary {W : E → ℝ} {G : ℝ → ℝ} {s₀ : ℝ}
    (hW : ∀ y, 0 ≤ W y) (hG : ∀ s, s₀ ≤ s → G s = 0)
    (x : ι → E) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (h₁ : ∑ i, c i = 1)
    (hcut : ∀ i, s₀ < c i * W 0) :
    let ρ := Measure.sum fun i => ENNReal.ofReal (c i) • Measure.dirac (x i)
    let D := fun y => G (∫ z, W (y - z) ∂ρ) ^ 2 / 2
    IsProbabilityMeasure ρ ∧
    (∀ ψ : E → ℝ, (∫ y, D y * (Δ ψ) y ∂ρ) = 0) ∧
    ∀ (T : ℝ) (φ : ℝ → E → ℝ),
      (∀ y, AbsolutelyContinuousOnInterval (fun t => φ t y) 0 T) → (∀ y, φ T y = 0) →
      (∫ t in (0 : ℝ)..T, ∫ y, deriv (fun s => φ s y) t + D y * (Δ (φ t)) y ∂ρ) +
        (∫ y, φ 0 y ∂ρ) = 0 := by
  intro ρ D
  have eval (f : E → ℝ) : (∫ y, f y ∂ρ) = ∑ i, c i * f (x i) := by
    unfold ρ
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
    simp only [ENNReal.toReal_ofReal (hc _), smul_eq_mul]
  have stop (i : ι) : D (x i) = 0 := by
    have bound : s₀ ≤ ∫ z, W (x i - z) ∂ρ := by
      rw [eval]
      apply (hcut i).le.trans
      simpa only [sub_self] using Finset.single_le_sum
        (f := fun j => c j * W (x i - x j)) (fun j _ => mul_nonneg (hc j) (hW _))
        (Finset.mem_univ i)
    simp [D, hG _ bound]
  have hsum : HasSum c 1 := h₁ ▸ hasSum_fintype c
  refine ⟨hsum.isProbabilityMeasure_sum_dirac (d := x) hc, ?_, ?_⟩
  · intro ψ
    simp [eval, stop]
  · intro T φ hφ hT
    simp only [eval, stop, zero_mul, add_zero]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (hφ (x i)).intervalIntegrable_deriv.const_mul (c i)), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [intervalIntegral.integral_const_mul, (hφ (x i)).integral_deriv_eq_sub, hT]
    simp

end Domains.Biology.PatternFormation
