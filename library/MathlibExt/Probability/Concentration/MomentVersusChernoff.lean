/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The best moment bound is at least as good as the best Chernoff bound

Let $X \ge 0$ be a random variable and $t > 0$. Markov's inequality applied to $X^p$ gives the
moment bound $\Pr(X \ge t) \le \mathbb E[X^p] / t^p$ for every $p \in \mathbb N$, and applied to
$e^{\lambda X}$ it gives the Chernoff bound
$\Pr(X \ge t) \le \mathbb E[e^{\lambda X}] / e^{\lambda t}$ for every $\lambda > 0$. The best
moment bound is never larger than the best Chernoff bound.

## Main statements

* `ProbabilityTheory.measure_ge_le_iInf_moment_le_iInf_chernoff`: the tail is at most the best
  moment bound, which is at most the best Chernoff bound.

## Implementation notes

Moments and exponential moments are lower Lebesgue integrals, valued in $[0, \infty]$, so no
integrability is assumed and the measure need not be finite. Let $m$ be the infimum of the moment
bounds, so that $\mathbb E[X^p] \ge m\, t^p$ for every $p$. Integrating the exponential series
$e^{\lambda X} = \sum_p \lambda^p X^p / p!$ term by term gives
$\mathbb E[e^{\lambda X}] = \sum_p (\lambda^p / p!)\, \mathbb E[X^p] \ge m\, e^{\lambda t}$.
-/

public section

open MeasureTheory Real
open scoped ENNReal Nat

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

-- The exponential series of `exp (l y)` in `[0, ∞]`, for `l ≥ 0` and `y ≥ 0`.
private theorem ofReal_exp_mul_eq_tsum {l y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) :
    ENNReal.ofReal (exp (l * y)) =
      ∑' p : ℕ, ENNReal.ofReal (l ^ p / p !) * ENNReal.ofReal (y ^ p) := by
  have hexp : exp (l * y) = ∑' p : ℕ, (l * y) ^ p / p ! := by
    rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by positivity)
    (Real.summable_pow_div_factorial _)]
  refine tsum_congr fun p ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

-- For every `l ≥ 0`, the infimum over `p` of `E[X ^ p] / t ^ p` is at most
-- `E[exp (l X)] / exp (l t)`, with both expectations lower integrals in `[0, ∞]`.
theorem iInf_lintegral_pow_div_le_lintegral_exp_div (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {t : ℝ} (ht : 0 < t) {l : ℝ} (hl : 0 ≤ l) :
    ⨅ p : ℕ, (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) / ENNReal.ofReal (t ^ p) ≤
      (∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂μ) / ENNReal.ofReal (exp (l * t)) := by
  set m := ⨅ p : ℕ, (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) / ENNReal.ofReal (t ^ p) with hm
  -- Every moment is at least `m t ^ p`.
  have hmom (p : ℕ) : m * ENNReal.ofReal (t ^ p) ≤ ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (pow_pos ht p)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 (iInf_le _ p)
  -- The exponential moment is the series of the moments.
  have hseries : ∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂μ =
      ∑' p : ℕ, ENNReal.ofReal (l ^ p / p !) * ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ := by
    calc ∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂μ
        = ∫⁻ ω, ∑' p : ℕ, ENNReal.ofReal (l ^ p / p !) * ENNReal.ofReal (X ω ^ p) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hX0] with ω hω
          exact ofReal_exp_mul_eq_tsum hl hω
      _ = ∑' p : ℕ, ∫⁻ ω, ENNReal.ofReal (l ^ p / p !) * ENNReal.ofReal (X ω ^ p) ∂μ :=
          lintegral_tsum fun p ↦
            ((ENNReal.measurable_ofReal.comp_aemeasurable (hX.pow_const p)).const_mul _)
      _ = _ := tsum_congr fun p ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlow : m * ENNReal.ofReal (exp (l * t)) ≤ ∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂μ := by
    rw [hseries, ofReal_exp_mul_eq_tsum hl ht.le, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p ↦ ?_
    calc m * (ENNReal.ofReal (l ^ p / p !) * ENNReal.ofReal (t ^ p))
        = ENNReal.ofReal (l ^ p / p !) * (m * ENNReal.ofReal (t ^ p)) := by ring
      _ ≤ ENNReal.ofReal (l ^ p / p !) * ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ := by
          gcongr
          exact hmom p
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (exp_pos _)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 hlow

/-- **The best moment bound is at least as good as the best Chernoff bound.** Let $\mu$ be a
measure on a measurable space $\Omega$, for example a probability measure (it need not be
finite), let $X : \Omega \to \mathbb R$ be almost everywhere measurable with $X \ge 0$ almost
everywhere, and let $t > 0$. For a nonnegative function $Y$ write
$\mathbb E[Y] = \int Y \, d\mu \in [0, \infty]$, which may be infinite: no integrability is
assumed. Then:

1. $\mu(\{\omega : X(\omega) \ge t\}) \le \inf_{p \in \mathbb N} \mathbb E[X^p] / t^p$;
2. $\inf_{p \in \mathbb N} \mathbb E[X^p] / t^p \le
   \inf_{\lambda > 0} \mathbb E[e^{\lambda X}] / e^{\lambda t}$.

Here $X^0 = 1$, so the term $p = 0$ is $\mu(\Omega)$, and an infinite expectation divided by the
positive finite number $t^p$ or $e^{\lambda t}$ is $\infty$. The moment method, which applies
Markov's inequality to $X^p$, thus never gives a larger tail bound than the Chernoff method,
which applies it to $e^{\lambda X}$.

Source: derived here. Background: T. K. Philips and R. Nelson, *The Moment Bound Is Tighter Than
Chernoff's Bound for Positive Tail Probabilities*, The American Statistician, 1995 (not read;
unverified). -/
theorem measure_ge_le_iInf_moment_le_iInf_chernoff (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω} ≤ ⨅ p : ℕ, (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) / ENNReal.ofReal (t ^ p) ∧
      ⨅ p : ℕ, (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) / ENNReal.ofReal (t ^ p) ≤
        ⨅ (l : ℝ) (_ : 0 < l),
          (∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂μ) / ENNReal.ofReal (exp (l * t)) := by
  refine ⟨le_iInf fun p ↦ ?_,
    le_iInf₂ fun l hl ↦ iInf_lintegral_pow_div_le_lintegral_exp_div hX hX0 ht hl.le⟩
  have hpos : ENNReal.ofReal (t ^ p) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos ht p)).ne'
  have hsub : {ω | t ≤ X ω} ⊆ {ω | ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (X ω ^ p)} :=
    fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hω p)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  calc ENNReal.ofReal (t ^ p) * μ {ω | t ≤ X ω}
      ≤ ENNReal.ofReal (t ^ p) * μ {ω | ENNReal.ofReal (t ^ p) ≤ ENNReal.ofReal (X ω ^ p)} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ ≤ ∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ :=
        mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp_aemeasurable (hX.pow_const p)) _

end ProbabilityTheory
