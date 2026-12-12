/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High-order contact at a point without a second derivative -/

public section

open Filter Set Real
open scoped Topology

namespace RealAnalysis

private noncomputable def wave (m : ℕ) (x : ℝ) := x ^ (m + 3) * sin (x⁻¹ ^ (m + 1))

private noncomputable def slopeWave (m : ℕ) (x : ℝ) :=
  (m + 3 : ℝ) * (x ^ (m + 2) * sin (x⁻¹ ^ (m + 1))) -
    (m + 1 : ℝ) * (x * cos (x⁻¹ ^ (m + 1)))

private lemma small_product (k : ℕ) (g : ℝ → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    Tendsto (fun x : ℝ => x ^ (k + 1) * g x) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x : ℝ => |x ^ (k + 1)|)
  · intro x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg x)
  · simpa [Function.comp_def] using (continuous_abs.comp (continuous_pow (k + 1))).tendsto (0 : ℝ)

private lemma wave_deriv (m : ℕ) (x : ℝ) : HasDerivAt (wave m) (slopeWave m x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [slopeWave, zero_mul, zero_pow (by omega : m + 2 ≠ 0), mul_zero, sub_zero]
    apply ((small_product (m + 1) _ (fun y => abs_sin_le_one (y⁻¹ ^ (m + 1)))).mono_left
      nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    simp only [zero_add, wave, zero_pow (by omega : m + 3 ≠ 0), zero_mul, sub_zero, smul_eq_mul]
    rw [pow_succ y (m + 2)]
    field_simp
  · have hInv := hasDerivAt_inv hx
    have hphase := (hasDerivAt_pow (m + 1) x⁻¹).comp x hInv
    have h := (hasDerivAt_pow (m + 3) x).mul ((hasDerivAt_sin _).comp x hphase)
    convert h using 1
    · funext y; rfl
    · simp [slopeWave, Function.comp_def, pow_succ, inv_pow, field]
      ring

private lemma slopeWave_cont (m : ℕ) : Continuous (slopeWave m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have h₁ := (small_product (m + 1) _ (fun y => abs_sin_le_one (y⁻¹ ^ (m + 1)))).const_mul
      (m + 3 : ℝ)
    have h₂ := (small_product 0 _ (fun y => abs_cos_le_one (y⁻¹ ^ (m + 1)))).const_mul
      (m + 1 : ℝ)
    change Tendsto (fun y => slopeWave m y) (𝓝 0) (𝓝 (slopeWave m 0))
    simpa [slopeWave] using h₁.sub h₂
  · unfold slopeWave
    fun_prop (disch := assumption)

-- Hit any prescribed trigonometric phase arbitrarily near zero from the right.
private lemma phase_hits (m : ℕ) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Ioo 0 r, sin (y⁻¹ ^ (m + 1)) = sin θ ∧ cos (y⁻¹ ^ (m + 1)) = cos θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((r ^ (m + 1))⁻¹ - θ) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hn
  let t := θ + n * (2 * π)
  have hrt : (r ^ (m + 1))⁻¹ < t := by dsimp [t]; linarith
  have ht : 0 < t := (by positivity : 0 < (r ^ (m + 1))⁻¹).trans hrt
  let y := (t⁻¹) ^ ((m + 1 : ℕ) : ℝ)⁻¹
  have hpow : y ^ (m + 1) = t⁻¹ := rpow_inv_natCast_pow (inv_nonneg.mpr ht.le) (by omega)
  have hy : 0 < y := rpow_pos_of_pos (inv_pos.mpr ht) _
  have hyr : y < r := lt_of_pow_lt_pow_left₀ (m + 1) hr.le (by
    rw [hpow]; exact (inv_lt_comm₀ ht (pow_pos hr _)).mpr hrt)
  refine ⟨y, ⟨hy, hyr⟩, ?_, ?_⟩ <;> simp [inv_pow, hpow, t]

/-- **Arbitrarily high finite contact need not imply a second derivative.** For each natural
number $m$ there is a continuously differentiable real function $f$ with $f(0)=f'(0)=0$ and
$|f(x)|\le |x|^{m+3}$ for all real $x$, but $f'$ is not differentiable at zero.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §4.3, Exercise 4.3.8, p. 175, for cubic control and a first but no second derivative
at zero. The arbitrary finite order and continuous first derivative are derived here. -/
theorem exists_contDiff_one_high_contact_not_twice (m : ℕ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
      (∀ x, |f x| ≤ |x| ^ (m + 3)) ∧ ¬ DifferentiableAt ℝ (deriv f) 0 := by
  have hD : deriv (wave m) = slopeWave m := funext (fun x => (wave_deriv m x).deriv)
  have hzero : slopeWave m 0 = 0 := by simp [slopeWave]
  refine ⟨wave m, contDiff_one_iff_deriv.mpr ⟨fun x => (wave_deriv m x).differentiableAt,
    hD ▸ slopeWave_cont m⟩, by simp [wave], hD ▸ hzero, fun x => ?_, ?_⟩
  · rw [wave, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  · rw [hD]
    intro hd
    let d := deriv (slopeWave m) 0
    have hlim := hd.hasDerivAt.tendsto_slope_zero_right
    have hev := (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp hev
    have at_phase (θ : ℝ) (hs : sin θ = 0) : |-(m + 1 : ℝ) * cos θ - d| < 1 / 2 := by
      obtain ⟨y, hy, hsin, hcos⟩ := phase_hits m θ hr
      have hb := hlocal (y := y) (by simpa [Real.dist_eq, abs_of_pos hy.1] using hy.2) hy.1
      change dist (y⁻¹ * (slopeWave m (0 + y) - slopeWave m 0)) d < 1 / 2 at hb
      rw [zero_add, hzero, sub_zero, slopeWave, hsin, hs, hcos] at hb
      rw [Real.dist_eq, show y⁻¹ * ((m + 3 : ℝ) * (y ^ (m + 2) * 0) -
        (m + 1 : ℝ) * (y * cos θ)) = -(m + 1 : ℝ) * cos θ by field_simp [hy.1.ne']; ring] at hb
      exact hb
    have hplus := abs_lt.mp (at_phase 0 sin_zero)
    have hminus := abs_lt.mp (at_phase π sin_pi)
    rw [cos_zero] at hplus
    rw [cos_pi] at hminus
    linarith [hplus.1, hminus.2, Nat.cast_nonneg (α := ℝ) m]

end RealAnalysis
