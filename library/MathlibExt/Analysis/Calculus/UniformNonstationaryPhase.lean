/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Uniform decay for a compact family of oscillatory integrals

At each integration by parts, divide the amplitude by the normalized phase derivative and
then differentiate in the integration variable. Joint smoothness ensures that the resulting
amplitude still has a uniform bound on the compact parameter set.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace intervalIntegral

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Uniform nonstationary phase on an interval.** Let `K` be a compact subset of a real
normed space. Suppose the complex amplitude `A` and real factor `D` are smooth at every
point of `K` times the closed interval between `a` and `b`, with `D` nonzero there and `A`
zero near every point over either endpoint. For each natural `k` there exists a real `C`
such that for every `p ∈ K`, complex `t` and function `z` of modulus one with derivative
`t D(p,x) z(x)` throughout the interval, `‖t‖ ^ k` times the norm of the integral of
`A(p,x) z(x)` from `a` to `b` is at most `C`. -/
public theorem uniform_nonstationary_phase {K : Set P} (hK : IsCompact K) {a b : ℝ}
    {A : P × ℝ → ℂ} {D : P × ℝ → ℝ}
    (hA : ∀ q ∈ K ×ˢ [[a, b]], ContDiffAt ℝ ∞ A q)
    (hD : ∀ q ∈ K ×ˢ [[a, b]], ContDiffAt ℝ ∞ D q)
    (hne : ∀ q ∈ K ×ˢ [[a, b]], D q ≠ 0)
    (hz : ∀ p ∈ K, ∀ x ∈ ({a, b} : Set ℝ), A =ᶠ[𝓝 (p, x)] 0) (k : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ (t : ℂ) (z : ℝ → ℂ), (∀ x ∈ [[a, b]], ‖z x‖ = 1) →
      (∀ x ∈ [[a, b]], HasDerivAt z (t * D (p, x) * z x) x) →
        ‖t‖ ^ k * ‖∫ x in a..b, A (p, x) * z x‖ ≤ C := by
  induction k generalizing A with
  | zero =>
    obtain ⟨M, hM⟩ := (hK.prod isCompact_uIcc).exists_bound_of_continuousOn
      (f := A) (fun q hq ↦ (hA q hq).continuousAt.continuousWithinAt)
    refine ⟨M * |b - a|, fun p hp t z h1 _ ↦ ?_⟩
    rw [pow_zero, one_mul]
    apply norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul, h1 x (uIoc_subset_uIcc hx), mul_one]
    exact hM _ ⟨hp, uIoc_subset_uIcc hx⟩
  | succ k ih =>
    let B := fun q ↦ (D q)⁻¹ • A q
    let F := fun q ↦ fderiv ℝ B q (0, 1)
    have hB (q) (hq : q ∈ K ×ˢ [[a, b]]) : ContDiffAt ℝ ∞ B q :=
      ((hD q hq).inv (hne q hq)).smul (hA q hq)
    have hF (q) (hq : q ∈ K ×ˢ [[a, b]]) : ContDiffAt ℝ ∞ F q :=
      ((hB q hq).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hBz (p) (hp : p ∈ K) (x) (hx : x ∈ ({a, b} : Set ℝ)) : B =ᶠ[𝓝 (p, x)] 0 := by
      filter_upwards [hz p hp x hx] with q hq using by simp [B, hq]
    have hFz (p) (hp : p ∈ K) (x) (hx : x ∈ ({a, b} : Set ℝ)) : F =ᶠ[𝓝 (p, x)] 0 := by
      filter_upwards [(hBz p hp x hx).fderiv (𝕜 := ℝ)] with q hq
      change fderiv ℝ B q (0, 1) = 0
      rw [hq]
      simp
    obtain ⟨C, hC⟩ := ih hF hFz
    refine ⟨C, fun p hp t z h1 hd ↦ ?_⟩
    have hdB (x) (hx : x ∈ [[a, b]]) : HasDerivAt (fun u ↦ B (p, u)) (F (p, x)) x :=
      ((hB (p, x) ⟨hp, hx⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))
    have hc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : P × ℝ → E}
        (hg : ∀ q ∈ K ×ˢ [[a, b]], ContDiffAt ℝ ∞ g q) : ContinuousOn (fun u ↦ g (p, u)) [[a, b]] :=
      fun x hx ↦ ((hg (p, x) ⟨hp, hx⟩).continuousAt.comp
        (f := fun u ↦ (p, u)) (by fun_prop)).continuousWithinAt
    have hv : ContinuousOn (fun x ↦ t * D (p, x) * z x) [[a, b]] :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hc hD))).mul
        (HasDerivAt.continuousOn hd)
    have hparts := integral_mul_deriv_eq_deriv_mul hdB hd (hc hF).intervalIntegrable
      hv.intervalIntegrable
    have he : t * (∫ x in a..b, A (p, x) * z x) = -(∫ x in a..b, F (p, x) * z x) := by
      rw [← integral_const_mul]
      refine (integral_congr (g := fun x ↦ B (p, x) * (t * D (p, x) * z x)) ?_).trans ?_
      · intro x hx
        have hn : (D (p, x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne (p, x) ⟨hp, hx⟩)
        simp only [B, Complex.real_smul, Complex.ofReal_inv]
        field_simp
      · rw [hparts, (hBz p hp a (by simp)).eq_of_nhds, (hBz p hp b (by simp)).eq_of_nhds]
        simp
    rw [pow_succ, mul_assoc, ← norm_mul, he, norm_neg]
    exact hC p hp t z h1 hd

end intervalIntegral
