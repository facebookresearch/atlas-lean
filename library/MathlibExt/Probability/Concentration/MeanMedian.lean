/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Median
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Mean and median under Gaussian concentration

For a real random variable `X` and `σ > 0`, a Gaussian tail around a center bounds the distance
from that center to the mean and to every median, by constants of order `σ`:

* if `P(|X - a| ≥ t) ≤ 2 exp(-t² / (2 σ²))` for every `t > 0`, then `X` is integrable and
  `|E X - a| ≤ E |X - a| ≤ σ √(2π)`;
* if `P(|X - c| ≥ t) ≤ 2 exp(-t² / (2 σ²))` for every `t > 0`, then every median `m` of `X`
  (`IsMedian`, for the law of `X`) satisfies `|m - c| ≤ σ √(2 log 4)`.

With a median as the center, the first bounds the distance from the median to the mean; with the
mean as the center, the second does. Both are `mean_median_of_gaussian_tail`.

## Implementation notes

The first bound is the layer-cake formula `E |X - a| = ∫_0^∞ P(|X - a| ≥ t) dt` with Mathlib's
Gaussian integral `integral_gaussian_Ioi`. For the second, if `m - c = s > 0`, then
`1 / 2 ≤ P(X ≥ m) ≤ P(|X - c| ≥ s) ≤ 2 exp(-s² / (2 σ²))`, so `s² ≤ 2 σ² log 4`; the case
`m < c` is symmetric.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Real Set

/-- **Mean and median under Gaussian concentration.** Let $X$ be a real random variable on a
probability space and let $\sigma > 0$. A median of $X$ is a real number $m$ with
$\Pr(X \le m) \ge 1/2$ and $\Pr(X \ge m) \ge 1/2$. Then:

1. if $a$ is a real number with
   $\Pr(\lvert X - a \rvert \ge t) \le 2 e^{-t^2/(2\sigma^2)}$ for every $t > 0$, then $X$ is
   integrable and
   $\lvert \mathbb E X - a \rvert \le \mathbb E \lvert X - a \rvert \le \sigma \sqrt{2\pi}$;
2. if $c$ is a real number with
   $\Pr(\lvert X - c \rvert \ge t) \le 2 e^{-t^2/(2\sigma^2)}$ for every $t > 0$, then every
   median $m$ of $X$ satisfies $\lvert m - c \rvert \le \sigma \sqrt{2 \log 4}$.

Source: derived here. Background: M. Ledoux, *The Concentration of Measure Phenomenon*,
Mathematical Surveys and Monographs 89, American Mathematical Society, 2001 (not read;
unverified). -/
theorem mean_median_of_gaussian_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {σ : ℝ} (hσ : 0 < σ) :
    (∀ a : ℝ, (∀ t : ℝ, 0 < t →
        P.real {ω | t ≤ |X ω - a|} ≤ 2 * exp (-t ^ 2 / (2 * σ ^ 2))) →
      Integrable X P ∧ |(∫ ω, X ω ∂P) - a| ≤ ∫ ω, |X ω - a| ∂P ∧
        ∫ ω, |X ω - a| ∂P ≤ σ * √(2 * π)) ∧
    (∀ c : ℝ, (∀ t : ℝ, 0 < t →
        P.real {ω | t ≤ |X ω - c|} ≤ 2 * exp (-t ^ 2 / (2 * σ ^ 2))) →
      ∀ m : ℝ, IsMedian (P.map X) m → |m - c| ≤ σ * √(2 * log 4)) := by
  refine ⟨fun a htail => ?_, fun c htail m hm => ?_⟩
  · -- Item 1: the layer-cake formula and the Gaussian integral.
    set Y : Ω → ℝ := fun ω => |X ω - a| with hY
    have hYm : AEMeasurable Y P := continuous_abs.measurable.comp_aemeasurable (hX.sub_const a)
    have hY0 : 0 ≤ᵐ[P] Y := Filter.Eventually.of_forall fun ω => abs_nonneg _
    have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
    have hg : Integrable (fun t : ℝ => 2 * exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul 2
    have hgint : ∫ t in Ioi (0 : ℝ), 2 * exp (-(1 / (2 * σ ^ 2)) * t ^ 2) = σ * √(2 * π) := by
      rw [integral_const_mul, integral_gaussian_Ioi]
      have h1 : π / (1 / (2 * σ ^ 2)) = (σ * √(2 * π)) ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity)]
        field_simp
      rw [h1, sqrt_sq (by positivity)]
      ring
    have hlin : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (σ * √(2 * π)) := by
      rw [lintegral_eq_lintegral_meas_le P hY0 hYm, ← hgint,
        ofReal_integral_eq_lintegral_ofReal hg.integrableOn
          (Filter.Eventually.of_forall fun t => by positivity)]
      refine setLIntegral_mono (by fun_prop) fun t ht => ?_
      have h := htail t ht
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
      congr 2
      field_simp
    have hYi : Integrable Y P :=
      ⟨hYm.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hY0).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    have hXa : Integrable (fun ω => X ω - a) P :=
      (integrable_norm_iff (hX.sub_const a).aestronglyMeasurable).1 (by simpa [hY] using hYi)
    have hXi : Integrable X P := by
      convert hXa.add (integrable_const a) using 1
      funext ω
      simp
    refine ⟨hXi, ?_, ?_⟩
    · have h := norm_integral_le_integral_norm (μ := P) (fun ω => X ω - a)
      rw [integral_sub hXi (integrable_const a), integral_const, probReal_univ, one_smul] at h
      simpa [Real.norm_eq_abs] using h
    · rw [integral_eq_lintegral_of_nonneg_ae hY0 hYm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  · -- Item 2: a median far from the center would carry probability `1 / 2` in a thin tail.
    have hσc : 0 ≤ σ * √(2 * log 4) := by positivity
    -- A deviation `s > 0` whose tail has probability at least `1 / 2` is at most `σ √(2 log 4)`.
    have key : ∀ s : ℝ, 0 < s → 1 / 2 ≤ P.real {ω | s ≤ |X ω - c|} → s ≤ σ * √(2 * log 4) := by
      intro s hs h
      have h1 : 1 / 4 ≤ exp (-s ^ 2 / (2 * σ ^ 2)) := by linarith [htail s hs]
      have h2 : log (1 / 4) ≤ -s ^ 2 / (2 * σ ^ 2) := by
        rwa [← exp_le_exp, exp_log (by norm_num)]
      have h3 : s ^ 2 ≤ (σ * √(2 * log 4)) ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity), one_div, log_inv] at *
        rw [le_div_iff₀ (by positivity)] at h2
        nlinarith
      exact (pow_le_pow_iff_left₀ hs.le hσc two_ne_zero).1 h3
    have hmap : ∀ S : Set ℝ, MeasurableSet S → (P.map X).real S = P.real (X ⁻¹' S) := by
      intro S hS
      rw [Measure.real, Measure.map_apply_of_aemeasurable hX hS, Measure.real]
    rcases lt_trichotomy m c with hlt | heq | hgt
    · have hs := key (c - m) (sub_pos.2 hlt) ?_
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
        exact hs
      · refine hm.1.trans ((hmap _ measurableSet_Iic).trans_le (measureReal_mono ?_))
        intro ω hω
        change X ω ≤ m at hω
        change c - m ≤ |X ω - c|
        rw [abs_sub_comm]
        exact (by linarith : c - m ≤ c - X ω).trans (le_abs_self _)
    · rw [heq, sub_self, abs_zero]
      exact hσc
    · have hs := key (m - c) (sub_pos.2 hgt) ?_
      · rw [abs_of_pos (sub_pos.2 hgt)]
        exact hs
      · refine hm.2.trans ((hmap _ measurableSet_Ici).trans_le (measureReal_mono ?_))
        intro ω hω
        change m ≤ X ω at hω
        change m - c ≤ |X ω - c|
        exact (by linarith : m - c ≤ X ω - c).trans (le_abs_self _)

end ProbabilityTheory
