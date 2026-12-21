/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import MathlibExt.Analysis.ODE.ConstantInputRelaxation

/-!
# Exponential damping on an upper semicircle

On the upper semicircle `θ ↦ R e^{iθ}`, `0 ≤ θ ≤ π`, of radius `R > 0`, the factor `e^{isz}` with
`s > 0` has modulus `e^{-sR sin θ}`. Integrating against an amplitude bounded by `M` gives
`|∫ f(z) e^{isz} dz| ≤ π M / s`, a bound independent of the radius.

## Main results

* `Complex.norm_integral_upperSemicircle_mul_exp_le`: the bound for the oriented integral over the
  upper semicircle, written with Mathlib's `circleMap 0 R` on `[0, π]`.

## Implementation notes

On `[0, π]`, Jordan's inequality (Mathlib's `Real.mul_le_sin`, `2θ/π ≤ sin θ` for
`0 ≤ θ ≤ π/2`), applied at `θ` or at `π - θ`, gives `e^{-sR sin θ} ≤ e^{-kθ} + e^{-k(π - θ)}` with
`k = 2sR/π`. The integral of the right side over `[0, π]` is `2(1 - e^{-kπ})/k`, by
`MathlibExt.Biology.Biophysics.CompartmentKinetics.integral_exp_neg_mul_sub` and the reflection
`θ ↦ π - θ`. The modulus of the integral is bounded by
`intervalIntegral.norm_integral_le_of_norm_le`, which needs no integrability of the integrand, so
no continuity of the amplitude is assumed.

## References

* [D. R. Wilkins, *Course 214: Functions of a Complex Variable* (§8) (not read;
  unverified)][wilkins2008course214]
-/

open Real

public section

namespace Complex

/-- **Exponential damping on an upper semicircle.** Let $R > 0$ and $s > 0$, and traverse the
upper semicircle from $R$ to $-R$ by $\gamma_R(\theta) = R e^{i\theta}$, $0 \le \theta \le \pi$.
Let $f$ be a complex-valued function with $|f(z)| \le M$ on that arc. Then the oriented integral
$\int_{\gamma_R} f(z) e^{isz}\,dz = \int_0^\pi f(\gamma_R(\theta)) e^{is\gamma_R(\theta)}
\gamma_R'(\theta)\,d\theta$ satisfies
$$\left|\int_{\gamma_R} f(z) e^{isz}\,dz\right| \le \frac{\pi M}{s}.$$
No continuity of $f$ and no sign condition on $M$ are assumed (the bound gives $M \ge 0$), and only
the values of $f$ on the arc enter. Without continuity the integrand may fail to be integrable; then
the integral is $0$ by convention and the bound holds trivially.

Source: [D. R. Wilkins, *Course 214: Functions of a Complex Variable* (section 8, Applications of
Cauchy's Residue Theorem, Lemma 8.1 and its proof, p. 81) (not read;
unverified)][wilkins2008course214]. The proof is derived here, as is the statement without the
continuity of $f$ and the sign of $M$. -/
theorem norm_integral_upperSemicircle_mul_exp_le {R s M : ℝ} (hR : 0 < R) (hs : 0 < s)
    {f : ℂ → ℂ} (hf : ∀ θ ∈ Set.Icc 0 π, ‖f (circleMap 0 R θ)‖ ≤ M) :
    ‖∫ θ in (0 : ℝ)..π, deriv (circleMap 0 R) θ •
        (f (circleMap 0 R θ) * exp (I * s * circleMap 0 R θ))‖ ≤ π * M / s := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0 ⟨le_rfl, pi_pos.le⟩)
  set k : ℝ := 2 * s * R / π with hk
  have hkpos : 0 < k := by positivity
  -- On the arc, `|e^{isz}| = e^{-sR sin θ}`.
  have hre (θ : ℝ) : (I * s * circleMap 0 R θ).re = -(s * R * Real.sin θ) := by
    rw [circleMap_zero]
    simp [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  -- Jordan's inequality at `θ` or at `π - θ`.
  have hjordan (θ : ℝ) (hθ : θ ∈ Set.Icc 0 π) :
      Real.exp (-(s * R * Real.sin θ)) ≤ Real.exp (-k * θ) + Real.exp (-k * (π - θ)) := by
    obtain ⟨h0, hπ⟩ := hθ
    have hsR : 0 ≤ s * R := by positivity
    rcases le_total θ (π / 2) with h | h
    · have hsin := mul_le_mul_of_nonneg_left (mul_le_sin h0 h) hsR
      have hle : -(s * R * Real.sin θ) ≤ -k * θ := by
        rw [hk]
        have : 2 * s * R / π * θ = s * R * (2 / π * θ) := by ring
        linarith
      exact (Real.exp_le_exp.2 hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hsin := mul_le_mul_of_nonneg_left
        (mul_le_sin (sub_nonneg.2 hπ) (by linarith : π - θ ≤ π / 2)) hsR
      rw [Real.sin_pi_sub] at hsin
      have hle : -(s * R * Real.sin θ) ≤ -k * (π - θ) := by
        rw [hk]
        have : 2 * s * R / π * (π - θ) = s * R * (2 / π * (π - θ)) := by ring
        linarith
      exact (Real.exp_le_exp.2 hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  -- The pointwise bound on the integrand.
  have hbound (θ : ℝ) (hθ : θ ∈ Set.Icc 0 π) :
      ‖deriv (circleMap 0 R) θ • (f (circleMap 0 R θ) * exp (I * s * circleMap 0 R θ))‖ ≤
        R * M * (Real.exp (-k * θ) + Real.exp (-k * (π - θ))) := by
    rw [deriv_circleMap, norm_smul, norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one,
      abs_of_pos hR, norm_exp, hre]
    calc R * (‖f (circleMap 0 R θ)‖ * Real.exp (-(s * R * Real.sin θ)))
        ≤ R * (M * (Real.exp (-k * θ) + Real.exp (-k * (π - θ)))) := by
          gcongr
          · exact hf θ hθ
          · exact hjordan θ hθ
      _ = R * M * (Real.exp (-k * θ) + Real.exp (-k * (π - θ))) := by ring
  -- The integrals of the two exponentials.
  have hint1 : ∫ θ in (0 : ℝ)..π, Real.exp (-k * (π - θ)) = (1 - Real.exp (-k * π)) / k :=
    MathlibExt.Biology.Biophysics.CompartmentKinetics.integral_exp_neg_mul_sub hkpos.ne' π
  have hint2 : ∫ θ in (0 : ℝ)..π, Real.exp (-k * θ) = (1 - Real.exp (-k * π)) / k := by
    rw [← hint1]
    have h := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-k * x)) π
      (a := 0) (b := π)
    simp only [sub_self, sub_zero] at h
    exact h.symm
  have hc1 : Continuous fun θ : ℝ => Real.exp (-k * θ) := by fun_prop
  have hc2 : Continuous fun θ : ℝ => Real.exp (-k * (π - θ)) := by fun_prop
  have he : 0 ≤ Real.exp (-k * π) := (Real.exp_pos _).le
  calc ‖∫ θ in (0 : ℝ)..π, deriv (circleMap 0 R) θ •
        (f (circleMap 0 R θ) * exp (I * s * circleMap 0 R θ))‖
      ≤ ∫ θ in (0 : ℝ)..π, R * M * (Real.exp (-k * θ) + Real.exp (-k * (π - θ))) :=
        intervalIntegral.norm_integral_le_of_norm_le pi_pos.le
          (MeasureTheory.ae_of_all _ fun θ hθ => hbound θ ⟨hθ.1.le, hθ.2⟩)
          ((continuous_const.mul (hc1.add hc2)).intervalIntegrable _ _)
    _ = R * M * (2 * ((1 - Real.exp (-k * π)) / k)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), hint1, hint2]
        ring
    _ = π * M * (1 - Real.exp (-k * π)) / s := by
        rw [hk]
        field_simp
    _ ≤ π * M / s :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg pi_pos.le hM)
          (by linarith : 1 - Real.exp (-k * π) ≤ 1)) hs.le

end Complex
