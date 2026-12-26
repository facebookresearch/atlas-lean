/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DonskerVaradhan
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Average
import MathlibExt.Probability.PACBayes
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exponential weights over an infinite set of experts

In prediction with expert advice, the set of experts may be infinite: a probability space `(X, ν)`,
for instance a cube with the Lebesgue law. In each round `t = 0, 1, …` every expert `x` earns a
reward `f t x ∈ [0, 1]`. Exponential weights with learning rate `η` plays in round `t` the law
`p_t = expWeights ν η f t`, whose density with respect to `ν` is proportional to `e^{η F_t}`, where
`F_t = ∑_{s < t} f s` is the cumulative reward (Mathlib's `Measure.tilted`), and earns
`∫ f t dp_t`. The bounds hold for every sequence of rewards, and `p_t` depends only on the rewards
before round `t`: so they also hold when an adversary chooses `f t` after seeing `p_0, …, p_t`.

* `expWeights_regret_le`: after `n` rounds the cumulative reward of exponential weights is below
  the average cumulative reward under any law `ρ` by at most `KL(ρ ‖ ν) / η + η n / 8`, and below
  the average over any set `B` of positive measure by at most `log (1 / ν(B)) / η + η n / 8`.
* `expWeights_regret_le_lipschitz`: for rewards on `[0, 1]^d` that are `L`-Lipschitz for the
  maximum norm, the regret against every point is at most `n L r + d log (1 / r) / η + η n / 8` for
  every `r ∈ (0, 1]`, and at most `1 + √(d n log⁺ (n L) / 2)` for a tuned `η`. For fixed `d ≥ 1`
  and `L > 0` this is of order at most `√(d n log n)`, although the experts are uncountable. No
  lower bound is given.

For finitely many experts, `CSLibExt.MachineLearning.HedgeHoeffding` gives `log K / η + η n / 8`;
this is the first theorem for the uniform law on `K` points and a single point as the set `B`.

The proof is the usual potential argument: `W_t = ∫ e^{η F_t} dν` satisfies
`W_{t+1} = W_t ∫ e^{η f_t} dp_t ≤ W_t e^{η ∫ f_t dp_t + η² / 8}` by Hoeffding's lemma, and
`log W_n ≥ η ∫ F_n dρ - KL(ρ ‖ ν)` by the Donsker–Varadhan inequality
(`MathlibExt.InformationTheory.DonskerVaradhan`). For a measurable set `B` the law `ρ = ν(· | B)`
has relative entropy `log (1 / ν(B))`; the bound for `B` is proved directly, by Jensen's
inequality, `log W_n ≥ log ν(B) + η ⨍_B F_n`. For the cube, `B` is the set of the points within `r`
of `x`: its measure is at least `r^d`, and `F_n ≥ F_n(x) - n L r` there. The tuned bound takes
`r = 1 / (n L)` when `n L > 1`; when `n L ≤ 1`, the regret of a round is at most `L`.

Background: O.-A. Maillard and R. Munos, *Online Learning in Adversarial Lipschitz Environments*,
ECML 2010 (not read; unverified). Everything here is derived.
-/

@[expose] public section

open MeasureTheory Finset InformationTheory
open scoped ENNReal

namespace Cslib.MachineLearning.ContinuousExponentialWeights

variable {X : Type*} [MeasurableSpace X]

-- The exponential-weights law of round `t`: the measure of density `e^{η F_t} / ∫ e^{η F_t} dν`
-- with respect to `ν`, where `F_t = ∑_{s < t} f s` (rounds are numbered from `0`). It is a
-- probability law when `ν` is one and the rewards are measurable and bounded.
@[nolint docBlame]
noncomputable def expWeights (ν : Measure X) (η : ℝ) (f : ℕ → X → ℝ) (t : ℕ) : Measure X :=
  ν.tilted fun x ↦ η * ∑ s ∈ range t, f s x

/-! ### Hoeffding's lemma and one round -/

-- Hoeffding's lemma: `∫ e^{η g} dμ ≤ e^{η ∫ g dμ + η² / 8}` for `g` with values in `[0, 1]`.
private theorem integral_exp_le_hoeffding (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (η : ℝ) :
    ∫ x, Real.exp (η * g x) ∂μ ≤ Real.exp (η * ∫ x, g x ∂μ + η ^ 2 / 8) := by
  set m := ∫ x, g x ∂μ
  have hm := MathlibExt.Probability.PACBayes.integral_exp_mul_sub_le μ hg (C := 1) hg01 (-η)
  have e1 : ∫ x, Real.exp (η * g x) ∂μ = Real.exp (η * m) * ∫ x, Real.exp (-η * (m - g x)) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [← Real.exp_add]
    ring_nf
  rw [e1, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (hm.trans (le_of_eq ?_)) (Real.exp_pos _).le
  congr 1
  ring

omit [MeasurableSpace X] in
-- The cumulative reward `F_t = ∑_{s < t} f s` lies in `[0, t]`.
private theorem cumulative_mem {f : ℕ → X → ℝ} (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (t : ℕ)
    (x : X) :
    0 ≤ ∑ s ∈ range t, f s x ∧ ∑ s ∈ range t, f s x ≤ t := by
  constructor
  · exact sum_nonneg fun s _ ↦ (hf01 s x).1
  · calc ∑ s ∈ range t, f s x ≤ ∑ _s ∈ range t, (1 : ℝ) := sum_le_sum fun s _ ↦ (hf01 s x).2
      _ = t := by simp

variable (ν : Measure X) [IsProbabilityMeasure ν] {f : ℕ → X → ℝ}

-- `x ↦ e^{η F_t(x)}` is integrable.
private theorem integrable_exp_cumulative (hf : ∀ t, Measurable (f t))
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (η : ℝ) (t : ℕ) :
    Integrable (fun x ↦ Real.exp (η * ∑ s ∈ range t, f s x)) ν := by
  refine (MathlibExt.InformationTheory.DonskerVaradhan.integrable_of_bounded
    (μ := ν) (f := fun x ↦ η * ∑ s ∈ range t, f s x)
    (measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ hf s)) (C := |η| * t)
    fun x ↦ ?_).2
  rw [abs_mul]
  have h := cumulative_mem hf01 t x
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg h.1]; exact h.2) (abs_nonneg _)

-- The laws of exponential weights are probability laws.
private theorem isProbabilityMeasure_expWeights (hf : ∀ t, Measurable (f t))
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (η : ℝ) (t : ℕ) :
    IsProbabilityMeasure (expWeights ν η f t) :=
  isProbabilityMeasure_tilted (integrable_exp_cumulative ν hf hf01 η t)

-- One round: `W_{t+1} ≤ W_t e^{η ∫ f_t dp_t + η² / 8}`, with `W_t = ∫ e^{η F_t} dν`.
private theorem integral_exp_succ_le (hf : ∀ t, Measurable (f t))
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (η : ℝ) (t : ℕ) :
    ∫ x, Real.exp (η * ∑ s ∈ range (t + 1), f s x) ∂ν ≤
      (∫ x, Real.exp (η * ∑ s ∈ range t, f s x) ∂ν) *
        Real.exp (η * ∫ x, f t x ∂(expWeights ν η f t) + η ^ 2 / 8) := by
  have := isProbabilityMeasure_expWeights ν hf hf01 η t
  have hW : 0 < ∫ x, Real.exp (η * ∑ s ∈ range t, f s x) ∂ν :=
    integral_exp_pos (integrable_exp_cumulative ν hf hf01 η t)
  have h1 := integral_exp_tilted (μ := ν) (fun x ↦ η * ∑ s ∈ range t, f s x)
    (fun x ↦ η * f t x)
  have h2 : (fun x ↦ η * ∑ s ∈ range t, f s x) + (fun x ↦ η * f t x) =
      fun x ↦ η * ∑ s ∈ range (t + 1), f s x := by
    funext x
    simp only [Pi.add_apply, sum_range_succ]
    ring
  rw [h2] at h1
  have h3 := integral_exp_le_hoeffding (expWeights ν η f t) (hf t) (hf01 t) η
  change ∫ x, Real.exp (η * f t x) ∂(expWeights ν η f t) = _ at h1
  rw [h1, div_le_iff₀ hW] at h3
  linarith

-- Over `n` rounds: `W_n ≤ e^{η ∑_t ∫ f_t dp_t + n η² / 8}`.
private theorem integral_exp_le (hf : ∀ t, Measurable (f t))
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (η : ℝ) :
    ∀ n : ℕ, ∫ x, Real.exp (η * ∑ s ∈ range n, f s x) ∂ν ≤
      Real.exp (η * ∑ t ∈ range n, ∫ x, f t x ∂(expWeights ν η f t) + n * η ^ 2 / 8)
  | 0 => by simp
  | n + 1 => by
    refine (integral_exp_succ_le ν hf hf01 η n).trans ?_
    calc (∫ x, Real.exp (η * ∑ s ∈ range n, f s x) ∂ν) *
          Real.exp (η * ∫ x, f n x ∂(expWeights ν η f n) + η ^ 2 / 8) ≤
        Real.exp (η * ∑ t ∈ range n, ∫ x, f t x ∂(expWeights ν η f t) + n * η ^ 2 / 8) *
          Real.exp (η * ∫ x, f n x ∂(expWeights ν η f n) + η ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right (integral_exp_le hf hf01 η n) (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_add, sum_range_succ]
          push_cast
          ring_nf

/-! ### The regret against a law -/

/-- **Exponential weights over a probability space of experts has regret at most
$\mathrm{KL}(\rho \,\|\, \nu)/\eta + \eta n/8$ against every law $\rho$.** Let $(X, \nu)$ be a
probability space of experts, let $f_0, f_1, \dots$ be measurable rewards $X \to [0, 1]$, let
$\eta > 0$, and write $F_t = \sum_{s < t} f_s$. In round $t$ exponential weights with learning rate
$\eta$ plays the law $p_t$ with density $e^{\eta F_t} / \int e^{\eta F_t} \, d\nu$ with respect to
$\nu$ and earns $\int f_t \, dp_t$. After $n$ rounds:

1. for every probability law $\rho$ on $X$ with finite relative entropy
   $\mathrm{KL}(\rho \,\|\, \nu)$,
   $$\int F_n \, d\rho - \sum_{t < n} \int f_t \, dp_t \le \frac{\mathrm{KL}(\rho \,\|\, \nu)}{\eta}
   + \frac{\eta n}{8};$$
2. for every set $B$ with $\nu(B) > 0$, the average of $F_n$ over $B$ under $\nu$ exceeds
   $\sum_{t < n} \int f_t \, dp_t$ by at most $\log(1/\nu(B))/\eta + \eta n/8$.

Source: derived here (the statement and its proof). Background: O.-A. Maillard and R. Munos,
*Online Learning in Adversarial Lipschitz Environments*, ECML 2010 (not read; unverified). -/
theorem expWeights_regret_le (hf : ∀ t, Measurable (f t)) (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1)
    {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (∀ (ρ : Measure X) [IsProbabilityMeasure ρ], klDiv ρ ν ≠ ⊤ →
      ∫ x, ∑ t ∈ range n, f t x ∂ρ - ∑ t ∈ range n, ∫ x, f t x ∂(expWeights ν η f t) ≤
        (klDiv ρ ν).toReal / η + η * n / 8) ∧
    ∀ B, 0 < ν B →
      (⨍ x in B, ∑ t ∈ range n, f t x ∂ν) - ∑ t ∈ range n, ∫ x, f t x ∂(expWeights ν η f t) ≤
        Real.log (1 / (ν B).toReal) / η + η * n / 8 := by
  set Sp := ∑ t ∈ range n, ∫ x, f t x ∂(expWeights ν η f t)
  set F : X → ℝ := fun x ↦ ∑ t ∈ range n, f t x with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun t _ ↦ hf t
  have hFb := cumulative_mem hf01 n
  have hint := integrable_exp_cumulative ν hf hf01 η n
  have hW : 0 < ∫ x, Real.exp (η * F x) ∂ν := integral_exp_pos hint
  have hup : Real.log (∫ x, Real.exp (η * F x) ∂ν) ≤ η * Sp + n * η ^ 2 / 8 := by
    rw [Real.log_le_iff_le_exp hW]
    exact integral_exp_le ν hf hf01 η n
  have hη' : η ≠ 0 := hη.ne'
  refine ⟨fun ρ _ hKL ↦ ?_, fun B hνB ↦ ?_⟩
  · -- Donsker–Varadhan with the test function `η F`.
    have hDV :=
      MathlibExt.InformationTheory.DonskerVaradhan.integral_sub_log_integral_exp_le_toReal_klDiv
      (μ := ρ) (ν := ν) (f := fun x ↦ η * F x) hKL (measurable_const.mul hFm) (C := η * n)
      fun x ↦ by
        rw [abs_mul, abs_of_pos hη, abs_of_nonneg (hFb x).1]
        exact mul_le_mul_of_nonneg_left (hFb x).2 hη.le
    rw [integral_const_mul] at hDV
    have h1 : η * (∫ x, F x ∂ρ - Sp) ≤ (klDiv ρ ν).toReal + η * (η * n / 8) := by nlinarith
    have h2 : ∫ x, F x ∂ρ - Sp ≤ ((klDiv ρ ν).toReal + η * (η * n / 8)) / η := by
      rw [le_div_iff₀ hη]; linarith
    calc ∫ x, F x ∂ρ - Sp ≤ ((klDiv ρ ν).toReal + η * (η * n / 8)) / η := h2
      _ = (klDiv ρ ν).toReal / η + η * n / 8 := by field_simp
  · -- Jensen on `B`: `log W_n ≥ log ν(B) + η ⨍_B F`.
    have hνB' : ν B ≠ ⊤ := measure_ne_top ν B
    have hνBr : 0 < (ν B).toReal := ENNReal.toReal_pos hνB.ne' hνB'
    have hJ := ConvexOn.map_set_average_le (μ := ν) (t := B) (s := Set.univ)
      (f := fun x ↦ η * F x) (g := Real.exp) convexOn_exp Real.continuous_exp.continuousOn
      isClosed_univ hνB.ne' hνB' (ae_of_all _ fun _ ↦ Set.mem_univ _)
      ((MathlibExt.InformationTheory.DonskerVaradhan.integrable_of_bounded (μ := ν)
        (f := fun x ↦ η * F x) (measurable_const.mul hFm) (C := η * n) fun x ↦ by
          rw [abs_mul, abs_of_pos hη, abs_of_nonneg (hFb x).1]
          exact mul_le_mul_of_nonneg_left (hFb x).2 hη.le).1.integrableOn)
      hint.integrableOn
    have havg : ⨍ x in B, η * F x ∂ν = η * ⨍ x in B, F x ∂ν := by
      rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [havg] at hJ
    have hsub : ∫ x in B, Real.exp (η * F x) ∂ν ≤ ∫ x, Real.exp (η * F x) ∂ν :=
      setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hset : ⨍ x in B, Real.exp (η * F x) ∂ν =
        (ν B).toReal⁻¹ * ∫ x in B, Real.exp (η * F x) ∂ν := by
      rw [setAverage_eq, smul_eq_mul, measureReal_def]
    rw [hset] at hJ
    have hlow : (ν B).toReal * Real.exp (η * ⨍ x in B, F x ∂ν) ≤ ∫ x, Real.exp (η * F x) ∂ν := by
      calc (ν B).toReal * Real.exp (η * ⨍ x in B, F x ∂ν) ≤
            (ν B).toReal * ((ν B).toReal⁻¹ * ∫ x in B, Real.exp (η * F x) ∂ν) :=
            mul_le_mul_of_nonneg_left hJ hνBr.le
        _ = ∫ x in B, Real.exp (η * F x) ∂ν := by field_simp
        _ ≤ _ := hsub
    have hlog := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul hνBr.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hl1 : Real.log (1 / (ν B).toReal) = -Real.log (ν B).toReal := by
      rw [one_div, Real.log_inv]
    rw [hl1]
    have h1 : η * ((⨍ x in B, F x ∂ν) - Sp) ≤ -Real.log (ν B).toReal + η * (η * n / 8) := by
      nlinarith
    have h2 : (⨍ x in B, F x ∂ν) - Sp ≤ (-Real.log (ν B).toReal + η * (η * n / 8)) / η := by
      rw [le_div_iff₀ hη]; linarith
    calc (⨍ x in B, F x ∂ν) - Sp ≤ (-Real.log (ν B).toReal + η * (η * n / 8)) / η := h2
      _ = -Real.log (ν B).toReal / η + η * n / 8 := by field_simp

/-! ### Lipschitz rewards on a cube -/

open unitInterval in
-- In `[0, 1]`, the points within `r ∈ (0, 1]` of `x` have length at least `r`.
private theorem le_volume_closedBall (x : unitInterval) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal r ≤ volume (Metric.closedBall x r) := by
  rw [unitInterval.volume_apply]
  set c := min (x : ℝ) (1 - r)
  have hc0 : 0 ≤ c := le_min x.2.1 (by linarith)
  have hcr : c + r ≤ 1 := by
    have : c ≤ 1 - r := min_le_right _ _
    linarith
  have hsub : Set.Icc c (c + r) ⊆ Subtype.val '' Metric.closedBall x r := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.trans ht.1, ht.2.trans hcr⟩
    refine ⟨⟨t, ht01⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    constructor
    · -- `t ≥ c ≥ x - r`.
      have : (x : ℝ) - r ≤ c := le_min (by linarith) (by linarith)
      linarith [ht.1]
    · -- `t ≤ c + r ≤ x + r`.
      have : c ≤ x := min_le_left _ _
      linarith [ht.2]
  calc ENNReal.ofReal r = volume (Set.Icc c (c + r)) := by
        rw [Real.volume_Icc]; congr 1; ring
    _ ≤ _ := measure_mono hsub

/-- **For Lipschitz rewards on a cube, exponential weights has regret at most
$1 + \sqrt{d n \log^+(nL)/2}$ against the best point.** Let $X = [0, 1]^d$ with the Lebesgue law,
and let the rewards $f_0, f_1, \dots : X \to [0, 1]$ be $L$-Lipschitz for the maximum norm,
$|f_t(x) - f_t(y)| \le L \max_i |x_i - y_i|$, with $L \ge 0$. Write $F_t = \sum_{s < t} f_s$. In
round $t$ exponential weights with learning rate $\eta \ge 0$ plays the law $p_t$ with density
$e^{\eta F_t} / \int_X e^{\eta F_t(y)} \, dy$ and earns $\int f_t \, dp_t$. After $n$ rounds, for
every point $x$:

1. for every $\eta > 0$ and every $r \in (0, 1]$,
   $$F_n(x) - \sum_{t < n} \int f_t \, dp_t \le n L r + \frac{d \log(1/r)}{\eta}
   + \frac{\eta n}{8};$$
2. for $\eta = \sqrt{8 d \log^+(nL)/n}$, where $\log^+ u = \max(\log u, 0)$ and $\log^+ 0 = 0$,
   $$F_n(x) - \sum_{t < n} \int f_t \, dp_t \le 1 + \sqrt{d n \log^+(nL)/2}.$$

Source: derived here (the statement and its proof). Background: O.-A. Maillard and R. Munos,
*Online Learning in Adversarial Lipschitz Environments*, ECML 2010 (not read; unverified). -/
theorem expWeights_regret_le_lipschitz {d : ℕ} (f : ℕ → (Fin d → unitInterval) → ℝ)
    (hf01 : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t x y, |f t x - f t y| ≤ L * dist x y) (n : ℕ) :
    (∀ η, 0 < η → ∀ x, ∀ r, 0 < r → r ≤ 1 →
      ∑ t ∈ range n, f t x - ∑ t ∈ range n, ∫ y, f t y ∂(expWeights volume η f t) ≤
        n * L * r + d * Real.log (1 / r) / η + η * n / 8) ∧
    ∀ x, ∑ t ∈ range n, f t x - ∑ t ∈ range n,
          ∫ y, f t y ∂(expWeights volume (√(8 * d * Real.posLog (n * L) / n)) f t) ≤
        1 + √(d * n * Real.posLog (n * L) / 2) := by
  have hf : ∀ t, Measurable (f t) := fun t ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal L hL0]
      exact hL t x y).continuous.measurable
  have part1 : ∀ η, 0 < η → ∀ x, ∀ r, 0 < r → r ≤ 1 →
      ∑ t ∈ range n, f t x - ∑ t ∈ range n, ∫ y, f t y ∂(expWeights volume η f t) ≤
        n * L * r + d * Real.log (1 / r) / η + η * n / 8 := by
    intro η hη x r hr0 hr1
    set B : Set (Fin d → unitInterval) := Set.univ.pi fun i ↦ Metric.closedBall (x i) r
    have hBm : MeasurableSet B :=
      MeasurableSet.univ_pi fun i ↦ Metric.isClosed_closedBall.measurableSet
    have hνB : ENNReal.ofReal r ^ d ≤ volume B := by
      rw [volume_pi_pi]
      calc ENNReal.ofReal r ^ d = ∏ _i : Fin d, ENNReal.ofReal r := by simp
        _ ≤ ∏ i, volume (Metric.closedBall (x i) r) :=
            Finset.prod_le_prod fun i _ ↦ le_volume_closedBall (x i) hr0 hr1
    have hνB0 : 0 < volume B :=
      lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hr0) d) hνB
    have hνBr : r ^ d ≤ (volume B).toReal := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) hνB
      rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0.le] at this
    obtain ⟨-, hB⟩ := expWeights_regret_le volume hf hf01 hη n
    have h1 := hB B hνB0
    -- On `B`, `F_n ≥ F_n(x) - n L r`.
    have hlow : ∑ t ∈ range n, f t x - n * L * r ≤ ⨍ y in B, ∑ t ∈ range n, f t y ∂volume := by
      have hpt : ∀ y ∈ B, ∑ t ∈ range n, f t x - n * L * r ≤ ∑ t ∈ range n, f t y := by
        intro y hy
        have hd : dist y x ≤ r := (dist_pi_le_iff hr0.le).2 fun i ↦ hy i (Set.mem_univ i)
        have : ∀ t, f t x - L * r ≤ f t y := fun t ↦ by
          have h := hL t y x
          have h2 : L * dist y x ≤ L * r := mul_le_mul_of_nonneg_left hd hL0
          linarith [neg_abs_le (f t y - f t x)]
        calc ∑ t ∈ range n, f t x - n * L * r = ∑ t ∈ range n, (f t x - L * r) := by
              rw [sum_sub_distrib]; simp; ring
          _ ≤ ∑ t ∈ range n, f t y := sum_le_sum fun t _ ↦ this t
      have hνB' : volume B ≠ ⊤ := measure_ne_top _ _
      rw [setAverage_eq, smul_eq_mul, measureReal_def]
      have hposr : 0 < (volume B).toReal := ENNReal.toReal_pos hνB0.ne' hνB'
      rw [le_inv_mul_iff₀ hposr]
      have hint : IntegrableOn (fun y ↦ ∑ t ∈ range n, f t y) B volume :=
        (Integrable.of_bound (Finset.measurable_sum _ fun t _ ↦ hf t).aestronglyMeasurable n
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (cumulative_mem hf01 n y).1]
            exact (cumulative_mem hf01 n y).2)).integrableOn
      calc (volume B).toReal * (∑ t ∈ range n, f t x - n * L * r) =
            ∫ _y in B, (∑ t ∈ range n, f t x - n * L * r) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ ∫ y in B, ∑ t ∈ range n, f t y ∂volume :=
            setIntegral_mono_on (integrableOn_const hνB') hint hBm hpt
    -- `log (1 / ν(B)) ≤ d log (1 / r)`.
    have hlog : Real.log (1 / (volume B).toReal) ≤ d * Real.log (1 / r) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by
        have := ENNReal.toReal_pos hνB0.ne' (measure_ne_top _ _); positivity) ?_
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (pow_pos hr0 d) hνBr
    have h2 : Real.log (1 / (volume B).toReal) / η ≤ d * Real.log (1 / r) / η :=
      div_le_div_of_nonneg_right hlog hη.le
    linarith
  refine ⟨part1, fun x ↦ ?_⟩
  rcases le_or_gt (n * L) 1 with hnL | hnL
  · -- For `n L ≤ 1`: any two rewards of a round differ by at most `L`.
    have hround : ∀ (η : ℝ) (t : ℕ), f t x - ∫ y, f t y ∂(expWeights volume η f t) ≤ L := by
      intro η t
      have := isProbabilityMeasure_expWeights volume hf hf01 η t
      have hint : Integrable (f t) (expWeights volume η f t) :=
        Integrable.of_bound (hf t).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf01 t y).1]
          exact (hf01 t y).2)
      have h : ∫ _y, (f t x - L) ∂(expWeights volume η f t) ≤
          ∫ y, f t y ∂(expWeights volume η f t) := by
        refine integral_mono (integrable_const _) hint fun y ↦ ?_
        have hd : dist x y ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun i ↦ by
          rw [Subtype.dist_eq, Real.dist_eq, abs_le]
          constructor <;> linarith [(x i).2.1, (x i).2.2, (y i).2.1, (y i).2.2]
        have h1 := (le_abs_self _).trans (hL t x y)
        have h2 : L * dist x y ≤ L * 1 := mul_le_mul_of_nonneg_left hd hL0
        change f t x - L ≤ f t y
        linarith
      rw [integral_const, probReal_univ, one_smul] at h
      linarith
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _t ∈ range n, L := sum_le_sum fun t _ ↦ hround _ t
      _ = n * L := by simp
      _ ≤ _ := hnL.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [Real.posLog_eq_log (hnL.le.trans (le_abs_self _))]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- With `d = 0` there is one expert, and the regret is `0`.
    have hc : ∀ (η : ℝ) (t : ℕ), ∫ y, f t y ∂(expWeights volume η f t) = f t x := fun η t ↦ by
      have := isProbabilityMeasure_expWeights volume hf hf01 η t
      rw [show f t = fun _ ↦ f t x from funext fun y ↦ congrArg (f t) (Subsingleton.elim y x)]
      simp
    simp only [hc, sub_self]
    positivity
  -- The tuned parameters `r = 1 / (n L)` and `η = √(8 d log (n L) / n)`.
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnL; linarith
    · exact_mod_cast h
  have hL1 : 0 < n * L := by linarith
  have hlog : 0 < Real.log (n * L) := Real.log_pos hnL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set u := d * Real.log (n * L) with hu
  have hu0 : 0 < u := by positivity
  set a := √(u * n / 8) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = u * n / 8 := Real.sq_sqrt (by positivity)
  have hη : √(8 * d * Real.log (n * L) / n) = 8 * a / n := by
    rw [show 8 * (d : ℝ) * Real.log (n * L) / n = (8 * a / n) ^ 2 by
      rw [div_pow, mul_pow, ha2]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hfinal : √(d * n * Real.log (n * L) / 2) = 2 * a := by
    rw [show (d : ℝ) * n * Real.log (n * L) / 2 = (2 * a) ^ 2 by rw [mul_pow, ha2]; ring]
    exact Real.sqrt_sq (by positivity)
  have h := part1 (8 * a / n) (by positivity) x (1 / (n * L)) (by positivity)
    ((div_le_one hL1).2 hnL.le)
  rw [hη, hfinal]
  have e1 : (n : ℝ) * L * (1 / (n * L)) = 1 := by rw [mul_one_div, div_self hL1.ne']
  have e2 : (d : ℝ) * Real.log (1 / (1 / (n * L))) / (8 * a / n) = a := by
    rw [one_div_one_div, ← hu]
    field_simp
    nlinarith [ha2]
  have e3 : 8 * a / n * n / 8 = a := by field_simp
  rw [e1, e2, e3] at h
  linarith

end Cslib.MachineLearning.ContinuousExponentialWeights
