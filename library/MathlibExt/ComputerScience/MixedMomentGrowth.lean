/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.Real

/-!
# Mixed moment growth implies mixed sub-exponential tails

A tail bound from mixed linear and square-root growth of real moments.

This module proves `ProbabilityTheory.mixedMomentGrowth_tail_le`: if `Y` is
almost everywhere strongly measurable and `eLpNorm Y p ≤ a * p + b * sqrt p`
for every real `p ≥ p₀` with `0 ≤ a`, `0 ≤ b` and `1 ≤ p₀`, then for every
`0 < δ < 1`, with `pδ = max p₀ (log (exp 1 / δ))`,
`M = a * pδ + b * sqrt pδ` and `t = exp 1 * M`, the tail
`μ.real {t < |Y|} ≤ δ` and `1 - δ ≤ μ.real {|Y| ≤ t}` hold.

The proof is the Markov argument. When `M = 0`, `eLpNorm` vanishes so
`Y =ᵐ 0` and the tail `{0 < |Y|}` is null. When `0 < M`,
Chebyshev-Markov at `pδ` gives
`μ {ofReal t ≤ ‖Y‖ₑ} ≤ (t⁻¹) ^ pδ * M ^ pδ = exp (-pδ) ≤ δ`
from `pδ ≥ log (exp 1 / δ)`; monotonicity transfers this to `{t < |Y|}`
through `‖Y‖ₑ = ofReal |Y|`. The two events cover `univ`, so the second
estimate follows from the first by `measureReal_union_le`.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT (2020), §2.2, Lemma 1 (moment-to-tail direction),
https://arxiv.org/abs/1910.07833. The lemma states the case `p₀ = 1`, where `pδ = log(exp(1) / δ)`.
The arbitrary-cutoff form adapts the Markov argument in Appendix A.
-/

open MeasureTheory

namespace ProbabilityTheory

/-- **Mixed moment growth implies mixed sub-exponential tails.** If the $L^p$ norm of a real random
variable $Y$ is at most $a p + b \sqrt{p}$ for every real $p \ge p_0$, where $a, b \ge 0$ and
$p_0 \ge 1$, then for every $\delta > 0$ the strict upper tail of the absolute value of $Y$ at
$e \, (a p_\delta + b \sqrt{p_\delta})$, with $p_\delta = \max(p_0, \log(e / \delta))$, has
probability at most $\delta$; the complementary event has probability at least $1 - \delta$.

No separate measurability assumption on `Y` is needed (finiteness of `eLpNorm` at `p₀` already
implies `AEStronglyMeasurable Y μ`).

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT (2020), §2.2, Lemma 1 (moment-to-tail direction),
https://arxiv.org/abs/1910.07833. The lemma states the case $p_0 = 1$, where
$p_\delta = \log(e/\delta)$, with the constants $a$ and $b$ swapped: it writes the moment bound
$\sqrt{p}\,a + pb$. The arbitrary-cutoff form adapts the Markov argument in Appendix A; the source
takes `0 < δ < 1`, and the trivial case `δ ≥ 1` (and dropping `AEStronglyMeasurable`) is derived
here. -/
public theorem mixedMomentGrowth_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (a b p₀ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₀ : 1 ≤ p₀)
    (hmoment : ∀ p : ℝ, p₀ ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (a * p + b * Real.sqrt p))
    (δ : ℝ) (hδ_pos : 0 < δ) :
    let pδ := max p₀ (Real.log (Real.exp 1 / δ))
    let t := Real.exp 1 * (a * pδ + b * Real.sqrt pδ)
    μ.real {ω | t < |Y ω|} ≤ δ ∧ 1 - δ ≤ μ.real {ω | |Y ω| ≤ t} := by
  intro pδ t
  have hp₀_le_pδ : p₀ ≤ pδ := le_max_left _ _
  have hlog_le_pδ : Real.log (Real.exp 1 / δ) ≤ pδ := le_max_right _ _
  have hpδ_ge_one : 1 ≤ pδ := le_trans hp₀ hp₀_le_pδ
  have hpδ_pos : 0 < pδ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hpδ_ge_one
  have hpδ_nonneg : 0 ≤ pδ := le_of_lt hpδ_pos
  have hM_nonneg : 0 ≤ a * pδ + b * Real.sqrt pδ := by positivity
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp1_nonneg : 0 ≤ Real.exp 1 := le_of_lt hexp1_pos
  have ht_eq : t = Real.exp 1 * (a * pδ + b * Real.sqrt pδ) := rfl
  have ht_nonneg : 0 ≤ t := by rw [ht_eq]; positivity
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hdiv_pos : 0 < Real.exp 1 / δ := by positivity
  have hexp_le : Real.exp 1 / δ ≤ Real.exp pδ := (Real.log_le_iff_le_exp hdiv_pos).mp hlog_le_pδ
  have hexp1_ge_one : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hexpp_pos : 0 < Real.exp pδ := Real.exp_pos pδ
  have hexp_neg_le : Real.exp (-pδ) ≤ δ := by
    have h1 : Real.exp 1 ≤ δ * Real.exp pδ := by
      have h2 := (div_le_iff₀ hδ_pos).mp hexp_le
      linarith
    have h3 : Real.exp 1 / Real.exp pδ ≤ δ := by
      rw [div_le_iff₀ hexpp_pos]
      linarith
    have h4 : Real.exp (-pδ) = (Real.exp pδ)⁻¹ := Real.exp_neg pδ
    have h5 : Real.exp 1 / Real.exp pδ = Real.exp 1 * Real.exp (-pδ) := by
      rw [h4, div_eq_mul_inv]
    have h6 : Real.exp 1 * Real.exp (-pδ) ≤ δ := by
      rw [← h5]
      exact h3
    have hexp_neg_pos : 0 < Real.exp (-pδ) := Real.exp_pos _
    calc Real.exp (-pδ) = 1 * Real.exp (-pδ) := by ring
      _ ≤ Real.exp 1 * Real.exp (-pδ) := by
          apply mul_le_mul_of_nonneg_right hexp1_ge_one (le_of_lt hexp_neg_pos)
      _ ≤ δ := h6
  have hunion : {ω | t < |Y ω|} ∪ {ω | |Y ω| ≤ t} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_or_ge t |Y ω|
  have hsecond_of_first : μ.real {ω | t < |Y ω|} ≤ δ → 1 - δ ≤ μ.real {ω | |Y ω| ≤ t} := by
    intro hfirst
    have hle : μ.real ({ω | t < |Y ω|} ∪ {ω | |Y ω| ≤ t})
        ≤ μ.real {ω | t < |Y ω|} + μ.real {ω | |Y ω| ≤ t} :=
      measureReal_union_le _ _
    rw [hunion, probReal_univ] at hle
    linarith
  have hp_ne_zero : ENNReal.ofReal pδ ≠ 0 := (ENNReal.ofReal_ne_zero_iff).mpr hpδ_pos
  have hp_ne_top : ENNReal.ofReal pδ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal pδ).toReal = pδ := ENNReal.toReal_ofReal hpδ_nonneg
  have hmoment_pδ : eLpNorm Y (ENNReal.ofReal pδ) μ
      ≤ ENNReal.ofReal (a * pδ + b * Real.sqrt pδ) :=
    hmoment pδ hp₀_le_pδ
  have hfirst : μ.real {ω | t < |Y ω|} ≤ δ := by
    by_cases hM0 : a * pδ + b * Real.sqrt pδ = 0
    · have ht0 : t = 0 := by rw [ht_eq, hM0, mul_zero]
      have heLp_zero : eLpNorm Y (ENNReal.ofReal pδ) μ = 0 := by
        have hle : eLpNorm Y (ENNReal.ofReal pδ) μ ≤ 0 := by
          rw [hM0, ENNReal.ofReal_zero] at hmoment_pδ
          exact hmoment_pδ
        exact le_antisymm hle bot_le
      have hY_eq : Y =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp_ne_zero).mp heLp_zero
      have hne_zero : μ {ω | Y ω ≠ 0} = 0 := by
        have hae : ∀ᵐ ω ∂μ, Y ω = 0 := hY_eq
        have h := (ae_iff).mp hae
        simpa using h
      have htail_sub : {ω | t < |Y ω|} ⊆ {ω | Y ω ≠ 0} := by
        intro ω hw
        simp only [Set.mem_ofPred_eq] at hw ⊢
        rw [ht0] at hw
        exact abs_pos.mp hw
      have htail_zero : μ {ω | t < |Y ω|} = 0 := measure_mono_null htail_sub hne_zero
      have htail_real_zero : μ.real {ω | t < |Y ω|} = 0 := by
        rw [measureReal_def, htail_zero, ENNReal.toReal_zero]
      rw [htail_real_zero]
      exact hδ_nonneg
    · have hM_pos : 0 < a * pδ + b * Real.sqrt pδ := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      have ht_pos : 0 < t := by rw [ht_eq]; positivity
      have hε_ne_zero : ENNReal.ofReal t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht_pos
      have hmarkov := meas_ge_le_mul_pow_eLpNorm_eNorm (μ := μ) (f := Y)
        (p := ENNReal.ofReal pδ) (ε := ENNReal.ofReal t) hp_ne_zero hp_ne_top
        hε_ne_zero (fun h => absurd h ENNReal.ofReal_ne_top)
      rw [hp_toReal] at hmarkov
      have hinv_eq : (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal t⁻¹ :=
        (ENNReal.ofReal_inv_of_pos ht_pos).symm
      rw [hinv_eq] at hmarkov
      have ht_inv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_nonneg
      have hrpow_inv : (ENNReal.ofReal t⁻¹) ^ pδ = ENNReal.ofReal (t⁻¹ ^ pδ) :=
        ENNReal.ofReal_rpow_of_nonneg ht_inv_nonneg hpδ_nonneg
      have hrpow_M : (ENNReal.ofReal (a * pδ + b * Real.sqrt pδ)) ^ pδ
          = ENNReal.ofReal ((a * pδ + b * Real.sqrt pδ) ^ pδ) :=
        ENNReal.ofReal_rpow_of_nonneg hM_nonneg hpδ_nonneg
      rw [hrpow_inv] at hmarkov
      have heLp_pow_le : eLpNorm Y (ENNReal.ofReal pδ) μ ^ pδ
          ≤ ENNReal.ofReal ((a * pδ + b * Real.sqrt pδ) ^ pδ) := by
        calc eLpNorm Y (ENNReal.ofReal pδ) μ ^ pδ
            ≤ (ENNReal.ofReal (a * pδ + b * Real.sqrt pδ)) ^ pδ :=
          ENNReal.rpow_le_rpow hmoment_pδ hpδ_nonneg
          _ = ENNReal.ofReal ((a * pδ + b * Real.sqrt pδ) ^ pδ) := hrpow_M
      have hμ_le_mid : μ {x | ENNReal.ofReal t ≤ ‖Y x‖ₑ}
          ≤ ENNReal.ofReal (t⁻¹ ^ pδ) * ENNReal.ofReal ((a * pδ + b * Real.sqrt pδ) ^ pδ) := by
        calc μ {x | ENNReal.ofReal t ≤ ‖Y x‖ₑ}
            ≤ ENNReal.ofReal (t⁻¹ ^ pδ) * eLpNorm Y (ENNReal.ofReal pδ) μ ^ pδ := hmarkov
          _ ≤ ENNReal.ofReal (t⁻¹ ^ pδ) * ENNReal.ofReal ((a * pδ + b * Real.sqrt pδ) ^ pδ) := by
            gcongr
      have hpow1_nonneg : 0 ≤ t⁻¹ ^ pδ := Real.rpow_nonneg ht_inv_nonneg pδ
      have hmul_eq : ENNReal.ofReal (t⁻¹ ^ pδ) * ENNReal.ofReal ((a * pδ + b * Real.sqrt pδ) ^ pδ)
          = ENNReal.ofReal (t⁻¹ ^ pδ * (a * pδ + b * Real.sqrt pδ) ^ pδ) :=
        (ENNReal.ofReal_mul hpow1_nonneg).symm
      rw [hmul_eq] at hμ_le_mid
      have hmul_rpow : (t⁻¹ * (a * pδ + b * Real.sqrt pδ)) ^ pδ
          = t⁻¹ ^ pδ * (a * pδ + b * Real.sqrt pδ) ^ pδ :=
        Real.mul_rpow ht_inv_nonneg hM_nonneg
      rw [← hmul_rpow] at hμ_le_mid
      have hexp1_ne_zero : Real.exp 1 ≠ 0 := ne_of_gt hexp1_pos
      have hM_ne_zero : a * pδ + b * Real.sqrt pδ ≠ 0 := ne_of_gt hM_pos
      have htM : t⁻¹ * (a * pδ + b * Real.sqrt pδ) = (Real.exp 1)⁻¹ := by
        rw [ht_eq]
        field_simp
      rw [htM] at hμ_le_mid
      have hexp_rpow : ((Real.exp 1)⁻¹ ^ pδ) = Real.exp (-pδ) := by
        have h1 : ((Real.exp 1)⁻¹ : ℝ) ^ pδ = (((Real.exp 1) ^ pδ))⁻¹ :=
          Real.inv_rpow hexp1_nonneg pδ
        rw [h1, Real.exp_one_rpow, ← Real.exp_neg]
      rw [hexp_rpow] at hμ_le_mid
      have hμ_le_δ : μ {x | ENNReal.ofReal t ≤ ‖Y x‖ₑ} ≤ ENNReal.ofReal δ :=
        le_trans hμ_le_mid (ENNReal.ofReal_le_ofReal hexp_neg_le)
      have hreal_le : μ.real {x | ENNReal.ofReal t ≤ ‖Y x‖ₑ} ≤ δ :=
        ENNReal.toReal_le_of_le_ofReal hδ_nonneg hμ_le_δ
      have hsub : {ω | t < |Y ω|} ⊆ {x | ENNReal.ofReal t ≤ ‖Y x‖ₑ} := by
        intro ω hw
        simp only [Set.mem_ofPred_eq] at hw ⊢
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hw)
      have hmono : μ.real {ω | t < |Y ω|} ≤ μ.real {x | ENNReal.ofReal t ≤ ‖Y x‖ₑ} :=
        measureReal_mono hsub
      exact le_trans hmono hreal_le
  exact ⟨hfirst, hsecond_of_first hfirst⟩

end ProbabilityTheory
