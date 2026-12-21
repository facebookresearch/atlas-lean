/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section

/-!
# The M/M/1 busy-period transform

In the M/M/1 queue with arrival rate `λ` and exponential service of rate `μ`, `0 < λ < μ`, the
service transform is `B̃(u) = μ / (μ + u)`, and the busy-period equation
`P̃(s) = B̃(s + λ − λ P̃(s))` becomes the quadratic `λ x² − (s + λ + μ) x + μ = 0`. This module
proves:

* `discriminant_nonneg`, `root_quadratic`: for `s ≥ 0` the quadratic has the real root
  `r(s) = (s + λ + μ − √((s + λ + μ)² − 4λμ)) / (2λ)`;
* `root_mem_Icc`, `eq_root_of_quadratic`: `r(s) ∈ [0, 1]`, and it is the only root in `[0, 1]`
  (the other root exceeds `1`);
* `busy_equation_iff_quadratic`: on `[0, 1]` the busy-period equation is the quadratic;
* `lst_eq_root`: if a law `ν` on `[0, ∞)` has a transform `s ↦ ∫ e^{−st} dν` satisfying the
  busy-period equation for every `s ≥ 0`, its transform is `r(s)`.

That the busy period of the M/M/1 queue satisfies the busy-period equation (the Kendall–Takács
equation) is a separate result, taken here as a hypothesis.

## References

* I. Adan and J. Resing, *Queueing Systems* (lecture notes, March 26, 2015), §7.9, Example 7.9.1,
  p. 74, and §4.6.2, pp. 38–39.
-/

open MeasureTheory Real Set

namespace ProbabilityTheory.MM1BusyPeriod

/-- The busy-period transform `r(s) = (s + λ + μ − √((s + λ + μ)² − 4λμ)) / (2λ)`.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9, Example 7.9.1, p. 74. -/
noncomputable def root (lam mu s : ℝ) : ℝ :=
  (s + lam + mu - √((s + lam + mu) ^ 2 - 4 * lam * mu)) / (2 * lam)

/-- The discriminant `(s + λ + μ)² − 4λμ` is nonnegative for `s, λ, μ ≥ 0`.

Derived here: it equals `s² + (μ − λ)² + 2s(λ + μ)`. -/
theorem discriminant_nonneg {lam mu s : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s) :
    0 ≤ (s + lam + mu) ^ 2 - 4 * lam * mu := by
  nlinarith [sq_nonneg (mu - lam), mul_nonneg hs (add_nonneg hlam hmu), sq_nonneg s]

/-- **The transform solves the quadratic.** For `λ > 0`, `μ, s ≥ 0`,
`λ r(s)² − (s + λ + μ) r(s) + μ = 0`.

Derived here.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9, Example 7.9.1, p. 74 (the
quadratic `λx² − (s + λ + μ)x + μ = 0`). -/
theorem root_quadratic {lam mu s : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hs : 0 ≤ s) :
    lam * root lam mu s ^ 2 - (s + lam + mu) * root lam mu s + mu = 0 := by
  have hD := discriminant_nonneg hlam.le hmu hs
  have hsq := Real.sq_sqrt hD
  unfold root
  generalize √((s + lam + mu) ^ 2 - 4 * lam * mu) = q at hsq ⊢
  have hl : lam ≠ 0 := hlam.ne'
  have e : lam * ((s + lam + mu - q) / (2 * lam)) ^ 2 - (s + lam + mu) * ((s + lam + mu - q) /
      (2 * lam)) + mu = (q ^ 2 - (s + lam + mu) ^ 2 + 4 * lam * mu) / (4 * lam) := by
    field_simp; ring
  rw [e, hsq]; ring

/-- **The transform lies in `[0, 1]`.** For `0 < λ < μ` and `s ≥ 0`, `0 ≤ r(s) ≤ 1`.

Derived here.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9, Example 7.9.1, p. 74 (the root
with `0 ≤ P̃(s) ≤ 1`). -/
theorem root_mem_Icc {lam mu s : ℝ} (hlam : 0 < lam) (hlm : lam < mu) (hs : 0 ≤ s) :
    root lam mu s ∈ Icc (0 : ℝ) 1 := by
  have hmu : 0 < mu := hlam.trans hlm
  have hD := discriminant_nonneg hlam.le hmu.le hs
  set S := s + lam + mu
  have hS : 0 ≤ S := by positivity
  have h2l : 0 < 2 * lam := by linarith
  unfold root
  constructor
  · apply div_nonneg _ h2l.le
    have : √((s + lam + mu) ^ 2 - 4 * lam * mu) ≤ S := by
      rw [Real.sqrt_le_left hS]; nlinarith [mul_pos hlam hmu]
    linarith
  · rw [div_le_one h2l]
    have hle : S - 2 * lam ≤ √((s + lam + mu) ^ 2 - 4 * lam * mu) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg hs hlam.le]
    linarith

/-- **The transform is the only root in `[0, 1]`.** For `0 < λ < μ` and `s ≥ 0`, every root
`x ∈ [0, 1]` of `λx² − (s + λ + μ)x + μ = 0` equals `r(s)`: the other root exceeds `1`.

Derived here.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9, Example 7.9.1, p. 74 (the
bounded root is kept). -/
theorem eq_root_of_quadratic {lam mu s x : ℝ} (hlam : 0 < lam) (hlm : lam < mu) (hs : 0 ≤ s)
    (hx : x ∈ Icc (0 : ℝ) 1) (hq : lam * x ^ 2 - (s + lam + mu) * x + mu = 0) :
    x = root lam mu s := by
  have hmu : 0 < mu := hlam.trans hlm
  have hD := discriminant_nonneg hlam.le hmu.le hs
  have hsq := Real.sq_sqrt hD
  have hq0 := Real.sqrt_nonneg ((s + lam + mu) ^ 2 - 4 * lam * mu)
  unfold root
  generalize √((s + lam + mu) ^ 2 - 4 * lam * mu) = q at hsq hq0 ⊢
  have hl : lam ≠ 0 := hlam.ne'
  have hrp : 1 < (s + lam + mu + q) / (2 * lam) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hfac : lam * (x - (s + lam + mu - q) / (2 * lam)) * (x - (s + lam + mu + q) / (2 * lam)) =
      lam * x ^ 2 - (s + lam + mu) * x + mu := by
    have e : lam * (x - (s + lam + mu - q) / (2 * lam)) * (x - (s + lam + mu + q) / (2 * lam)) =
        lam * x ^ 2 - (s + lam + mu) * x + ((s + lam + mu) ^ 2 - q ^ 2) / (4 * lam) := by
      field_simp; ring
    rw [e, hsq]; field_simp; ring
  rw [hq] at hfac
  set rp := (s + lam + mu + q) / (2 * lam)
  have hne : x - rp ≠ 0 := by linarith [hx.2]
  have := mul_eq_zero.mp hfac
  rcases this with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hlam.ne'
    · linarith
  · exact absurd h hne

/-- **The busy-period equation is the quadratic.** For `λ, μ > 0`, `s ≥ 0` and `x ∈ [0, 1]`,
`x = μ / (μ + (s + λ − λx))` exactly when `λx² − (s + λ + μ)x + μ = 0`.

Derived here, by clearing the positive denominator.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9, Example 7.9.1, p. 74
(substituting `B̃(u) = μ/(μ + u)` into the busy-period equation). -/
theorem busy_equation_iff_quadratic {lam mu s x : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hs : 0 ≤ s) (hx : x ∈ Icc (0 : ℝ) 1) :
    x = mu / (mu + (s + lam - lam * x)) ↔ lam * x ^ 2 - (s + lam + mu) * x + mu = 0 := by
  have hden : 0 < mu + (s + lam - lam * x) := by nlinarith [hx.2]
  rw [eq_div_iff hden.ne']
  constructor <;> intro h <;> linarith

/-- The Laplace–Stieltjes transform `s ↦ ∫ e^{−st} dν(t)` of a law `ν`.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9 (the transform
`P̃(s) = E[e^{−sP}]`). -/
noncomputable def lst (ν : Measure ℝ) (s : ℝ) : ℝ := ∫ t, exp (-(s * t)) ∂ν

/-- The transform of a probability law on `[0, ∞)` lies in `[0, 1]` for `s ≥ 0`.

Derived here. -/
theorem lst_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t) {s : ℝ}
    (hs : 0 ≤ s) : lst ν s ∈ Icc (0 : ℝ) 1 := by
  have hbd : ∀ᵐ t ∂ν, exp (-(s * t)) ≤ 1 :=
    hν.mono fun t ht => exp_le_one_iff.mpr (by nlinarith)
  have hint : Integrable (fun t => exp (-(s * t))) ν :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (by fun_prop : Continuous fun t : ℝ => exp (-(s * t))).aestronglyMeasurable
      (hbd.mono fun t ht => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact ht)
  refine ⟨integral_nonneg fun t => (exp_pos _).le, ?_⟩
  calc lst ν s ≤ ∫ _t, (1 : ℝ) ∂ν := integral_mono_ae hint (integrable_const 1) hbd
    _ = 1 := by simp

/-- **The M/M/1 busy-period transform.** Let `0 < λ < μ` and let `ν` be a probability law on
`[0, ∞)` whose transform satisfies the busy-period equation with exponential service,
`P̃(s) = μ / (μ + (s + λ − λ P̃(s)))`, for every `s ≥ 0`. Then for every `s ≥ 0`,
`P̃(s) = (s + λ + μ − √((s + λ + μ)² − 4λμ)) / (2λ)`.

Derived here, from `busy_equation_iff_quadratic` and `eq_root_of_quadratic`.

Source: I. Adan and J. Resing, *Queueing Systems* (2015), §7.9, Example 7.9.1, p. 74 (the M/M/1
busy-period transform); see also §4.6.2, pp. 38–39. -/
theorem lst_eq_root {lam mu : ℝ} (hlam : 0 < lam) (hlm : lam < mu) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hKT : ∀ s, 0 ≤ s → lst ν s = mu / (mu + (s + lam - lam * lst ν s))) {s : ℝ} (hs : 0 ≤ s) :
    lst ν s = root lam mu s := by
  have hmem := lst_mem_Icc hν hs
  exact eq_root_of_quadratic hlam hlm hs hmem
    ((busy_equation_iff_quadratic hlam (hlam.trans hlm) hs hmem).mp (hKT s hs))

end ProbabilityTheory.MM1BusyPeriod
