/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShell
import MathlibExt.Probability.Geometry.ThinShellFlow
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The Lee–Vempala thin-shell estimate

We use a deterministic localization argument. For the normalized tilts by
`exp (⟪c,x⟫ - t ‖x‖² / 2)`, write `V` for the variance of the radius and `S` for the
squared Hilbert–Schmidt norm of the raw second moment. The midpoint comparisons in
`ThinShellMoments` give `t V ≤ 16` and, via `ThinShellTensor`, control the variation
of `S`. The maximum principle in `ThinShellFlow` applied to `V² + t V³ - K S` then
gives `V² ≤ K S` at the starting law. We use the estimate on restrictions to balls
and pass to the limit *before* applying isotropy, since restriction need not
preserve the moment conditions. No stochastic differential equation is required.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal

namespace MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The restriction of a log-concave density to a measurable convex set, extended by `0`, is a
log-concave density. -/
public lemma restricted_density {p : E → ℝ} (hp : IsLogConcaveDensity p)
    {s : Set E} (hs : MeasurableSet s) (hc : Convex ℝ s) :
    IsLogConcaveDensity (s.indicator p) := by
  have h0 (x : E) : 0 ≤ s.indicator p x :=
    indicator_nonneg (fun _ _ => hp.2.1 _) _
  refine ⟨hp.1.indicator hs, h0, ?_⟩
  intro x y t ht ht'
  change (s.indicator p x) ^ (1 - t) * (s.indicator p y) ^ t ≤ _
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have hz := hc hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
      exact hp.2.2 x y t ht ht'
    · rw [indicator_of_notMem hy, Real.zero_rpow ht.ne', mul_zero]
      exact h0 _
  · rw [indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]
    exact h0 _

private lemma tendsto_ball_integral {f : E → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k : ℕ => ∫ x in Metric.closedBall 0 (k : ℝ), f x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have h := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Metric.closedBall (0 : E) (k : ℝ))
    (fun _ => measurableSet_closedBall)
    (fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)) hf.integrableOn
  rwa [Metric.iUnion_closedBall_nat, setIntegral_univ] at h

private lemma variance_sq_le [IsProbabilityMeasure μ] {p : E → ℝ} (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hi : Integrable (fun x => ‖x‖) μ) (hi₂ : Integrable (fun x => ‖x‖ ^ 2) μ)
    (hij : ∀ i j, Integrable (fun x => x i * x j) μ) :
    ((∫ x, ‖x‖ ^ 2 ∂μ) - (∫ x, ‖x‖ ∂μ) ^ 2) ^ 2 ≤ 10625000000 * secondMass μ := by
  let ν (k : ℕ) := μ.restrict (Metric.closedBall (0 : E) (k : ℝ))
  let a (k : ℕ) := ∫ _ : E, (1 : ℝ) ∂ν k
  have ha : Tendsto a atTop (𝓝 1) := by
    have h := tendsto_ball_integral (μ := μ) (integrable_const (1 : ℝ))
    rwa [show (∫ _ : E, (1 : ℝ) ∂μ) = 1 by simp] at h
  have hlim {f : E → ℝ} (hf : Integrable f μ) :
      Tendsto (fun k => (∫ x, f x ∂ν k) / a k) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have h := (tendsto_ball_integral hf).div ha one_ne_zero
    rw [div_one] at h
    exact h
  have hs : Tendsto (fun k => ∑ i, ∑ j, ((∫ x, x i * x j ∂ν k) / a k) ^ 2) atTop
      (𝓝 (secondMass μ)) := by
    unfold secondMass
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hlim (hij i j)).pow 2
  refine le_of_tendsto_of_tendsto (((hlim hi₂).sub ((hlim hi).pow 2)).pow 2)
    (hs.const_mul 10625000000) ?_
  filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one)] with k hk
  have hn : NeZero (ν k) := ⟨fun h => by
    have : 0 < a k := hk
    simp [a, h] at this⟩
  let s := Metric.closedBall (0 : E) (k : ℝ)
  have hsm : MeasurableSet s := measurableSet_closedBall
  have heq : ν k = volume.withDensity (fun x => ENNReal.ofReal (s.indicator p x)) := by
    change μ.restrict s = _
    rw [hd, restrict_withDensity hsm, ← withDensity_indicator hsm]
    exact congrArg (Measure.withDensity (volume : Measure E))
      (indicator_comp_of_zero (s := s) (f := p) ENNReal.ofReal_zero)
  exact Localization.radius_variance_sq_le_of_bounded (ae_restrict_mem hsm)
    (restricted_density hp hsm (convex_closedBall _ _)) heq

private lemma radius_integral_le (hμ : IsIsotropicLogConcave μ) :
    (∫⁻ x, ENNReal.ofReal ((‖x‖ - Real.sqrt (n : ℝ)) ^ 2) ∂μ) ≤
      ENNReal.ofReal (1000000 * Real.sqrt (n : ℝ)) := by
  obtain ⟨hprob, ⟨p, hp, hd⟩, _, hm⟩ := hμ
  have hii (i : Fin n) : Integrable (fun x => (x i) ^ 2) μ := by
    simpa only [sq] using (hm i i).1
  have hi₂ : Integrable (fun x => ‖x‖ ^ 2) μ := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ => hii i
  have hi : Integrable (fun x => ‖x‖) μ :=
    ((memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr hi₂).integrable
      (by norm_num)
  have he : (∫ x, ‖x‖ ^ 2 ∂μ) = n := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun i _ => hii i)]
    simp [sq, fun i => (hm i i).2]
  have hs : secondMass μ = n := by simp [secondMass, fun i j => (hm i j).2]
  have hb := variance_sq_le hp hd hi hi₂ (fun i j => (hm i j).1)
  rw [hs, he] at hb
  let m := ∫ x, ‖x‖ ∂μ
  have hsq (a : ℝ) : Integrable (fun x => (‖x‖ - a) ^ 2) μ := by
    simp_rw [sub_sq]
    exact (hi₂.sub ((hi.const_mul 2).mul_const a)).add (integrable_const _)
  have hvar (a : ℝ) : (∫ x, (‖x‖ - a) ^ 2 ∂μ) = n - 2 * m * a + a ^ 2 := by
    simp_rw [sub_sq]
    have hi' : Integrable (fun x => ‖x‖ ^ 2 - 2 * ‖x‖ * a) μ :=
      hi₂.sub ((hi.const_mul 2).mul_const a)
    rw [integral_add hi' (integrable_const _),
      integral_sub hi₂ ((hi.const_mul 2).mul_const a), integral_mul_const,
      integral_const_mul 2 (fun x => ‖x‖), integral_const, probReal_univ, one_smul, he]
  have hm0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hmn : m ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have h : 0 ≤ ∫ x, (‖x‖ - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [hvar] at h
    nlinarith
  have hv : (n : ℝ) - m ^ 2 ≤ 500000 * √(n : ℝ) := by
    change ((n : ℝ) - m ^ 2) ^ 2 ≤ 10625000000 * n at hb
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ),
      Nat.cast_nonneg (α := ℝ) n]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsq _) (ae_of_all _ fun _ => sq_nonneg _), hvar]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [mul_le_mul_of_nonneg_left hmn hm0, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)])

/-- **Lee–Vempala thin-shell bound.** There are a constant $C > 0$ and an integer $N \ge 3$
such that for every dimension $n \ge N$ the thin-shell width $\sigma_n \in [0, \infty]$ satisfies
$\sigma_n \le C n^{1/4}$. Here $\sigma_n$ is the square root of the supremum of
$\mathbb{E}\,(|X| - \sqrt{n})^2$ over isotropic log-concave random vectors $X$ in $\mathbb{R}^n$.

Source: Lee and Vempala, FOCS 2017, 998--1007 (not read; unverified);
catalogue `constants/20a.md` (not read; unverified). -/
public theorem leeVempala2017_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 4)) := by
  have hall (d : ℕ) : thinShellWidth d ≤ ENNReal.ofReal (1000 * Real.rpow (d : ℝ) (1 / 4)) := by
    unfold thinShellWidth
    refine le_trans (ENNReal.rpow_le_rpow (y := ENNReal.ofReal (1000000 * √(d : ℝ)))
      (sSup_le ?_) (by norm_num : (0 : ℝ) ≤ 1 / 2)) ?_
    · rintro v ⟨ν, hν, rfl⟩
      exact radius_integral_le hν
    · change ENNReal.ofReal (1000000 * √(d : ℝ)) ^ (1 / 2 : ℝ) ≤ _
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← sqrt_eq_rpow,
        sqrt_mul (by norm_num), show √(1000000 : ℝ) = 1000 by norm_num,
        sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
  exact ⟨1000, by norm_num, 3, le_rfl, fun d _ => hall d⟩

end MathlibExt.Probability.ThinShell
