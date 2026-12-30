/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation
import MathlibExt.Probability.Statistics.Assouad
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The expected maximum of random variables

Bounds on the expected maximum of finitely many real random variables: against the maximum of
their conditional expectations given a σ-algebra, for choices measurable for that σ-algebra, for
two variables, and for variables with a common mean, where the bounds are attained.

**Setting.** `Y_1, …, Y_n` (`n ≥ 1`) are integrable real random variables on a measure space; they
may depend on each other in any way. `𝒢` is a sub-σ-algebra on whose sets the measure is σ-finite
(for example a probability measure), and `X_i = E[Y_i | 𝒢]`.

* `integral_sup'_condExp_le`: `E max_i X_i ≤ E max_i Y_i`, the conditional Jensen inequality for
  the maximum, integrated.
* `integral_choice_eq_integral_condExp`: for a `𝒢`-measurable random index `J`,
  `E Y_J = E X_J ≤ E max_i X_i`; a `𝒢`-measurable index of a largest `X_i` exists and attains
  `E max_i X_i`.
* `integral_max_eq_add_integral_abs`: for two integrable variables,
  `E max(X_1, X_2) = (E X_1 + E X_2)/2 + E|X_1 - X_2|/2`; with a common mean `c`, the expected
  maximum is `c` plus half the mean absolute difference.
* `integral_sup'_le_add_sqrt`: for square-integrable variables `X_1, …, X_n` with the same mean
  `c` on a probability space, with `V = Var X_1 + ⋯ + Var X_n`, the expected maximum exceeds `c`
  by at most `√((n - 1)/n · V)` for any dependence, by at most `((n - 1)/n) √V` when they are
  pairwise uncorrelated, and by at most `σ (n - 1)/√n` when they are pairwise uncorrelated with the
  same variance `σ²` (`σ ≥ 0`). Pairwise independent square-integrable variables are pairwise
  uncorrelated, so the last two bounds hold under pairwise independence.
* `exists_integral_sup'_eq`: for every `n ≥ 1` the three bounds are attained, by variables on a
  probability space of `2n` points.

**Reading for best-of-n selection.** Let `Y_i` be the quality of the `i`-th of `n` sampled answers
and `𝒢` what a coarse judge sees. The first theorem says that a spread of the qualities around what
the judge sees never lowers the expected best; the second that a judge choosing from what it sees
gains nothing from that spread. So more diverse answers at the same average quality help only as
far as the judge can tell them apart. The last bound grows like `σ √n`, and so does the range of
the variables that attain it here; for variables with values in a fixed interval the expected
maximum stays in this interval (not formalized).

The first theorem follows from the conditional Jensen inequality for the convex function `max` on
`ℝⁿ`, and the second from `E[1{J = i} Y_i] = E[1{J = i} X_i]` for the `𝒢`-measurable events
`{J = i}`. For the fourth, the largest of `n` numbers exceeds their mean `x̄` by at most
`√((n - 1)/n · ∑_i (x_i - x̄)²)`, because its deviation is minus the sum of the other `n - 1`
deviations; Jensen's inequality for the square root and
`E ∑_i (X_i - X̄)² = V - Var(X_1 + ⋯ + X_n)/n` then give the three bounds, since
`Var(X_1 + ⋯ + X_n) = V` for pairwise uncorrelated variables. For the last, let `J` be uniform on
the `n` indices and `W = ±1` a fair sign independent of `J`. The variables `c + s (n 1{J = i} - 1)`
(`s ≥ 0`) attain the first bound, and the pairwise uncorrelated variables
`c + (σ/√n) (W + n 1{J = i} - 1)`, of variance `σ²`, attain the second and the third: in both cases
the largest one is the `J`-th. Under independence with equal variances the last bound is not
attained for `n = 2` by two fair variables `c ± σ` with `σ > 0`, whose expected maximum is
`c + σ/2` (not formalized).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach spaces*, A Series of
  Modern Surveys in Mathematics, Springer Cham, 2016 (not read; unverified)
* H. O. Hartley and H. A. David, *Universal Bounds for Mean Range and Extreme Observation*,
  Annals of Mathematical Statistics, 1954 (not read; unverified)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.Assouad (exists_measurable_argmin)
open MathlibExt.Probability.FiniteProbability (sampleMean sampleMean_eq_sum_div sum_sub_sampleMean
  sum_sq_sub_eq_sum_sq_sub_sampleMean_add)

namespace MathlibExt.Probability.ExpectedMaximum

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ}

/-! ### Helpers -/

-- The pointwise maximum of a finite family of integrable functions is integrable.
private theorem integrable_sup' [NeZero n] (Y : Fin n → Ω → ℝ) (hY : ∀ i, Integrable (Y i) μ) :
    Integrable (fun ω ↦ univ.sup' univ_nonempty fun i ↦ Y i ω) μ := by
  have h : (fun ω ↦ univ.sup' univ_nonempty fun i ↦ Y i ω) = univ.sup' univ_nonempty Y := by
    funext ω; rw [Finset.sup'_apply]
  rw [h]
  exact Finset.sup'_induction _ _ (p := fun f ↦ Integrable f μ) (fun f hf g hg ↦ hf.sup hg)
    fun i _ ↦ hY i

/-! ### The maximum of conditional expectations -/

/-- **The expected maximum of integrable random variables is at least the expected maximum of their
conditional expectations given a σ-algebra.** Let $\mu$ be a measure on a set $\Omega$ and
$\mathcal{G}$ a sub-σ-algebra on whose sets $\mu$ is σ-finite, for example when $\mu$ is a
probability measure. Let $n \ge 1$ and let $Y_1, \dots, Y_n$ be integrable real random variables on
$\Omega$; they may depend on each other in any way. Let $X_i = \mathbb{E}[Y_i \mid \mathcal{G}]$ be
the conditional expectation of $Y_i$ given $\mathcal{G}$, a fixed $\mathcal{G}$-measurable version,
and write $\mathbb{E}$ for the integral against $\mu$. Then
$\mathbb{E} \max_i X_i \le \mathbb{E} \max_i Y_i$. For best-of-n selection, with $Y_i$ the quality
of answer $i$ and $\mathcal{G}$ what a coarse judge sees: a spread of the qualities around what the
judge sees never lowers the expected best quality.

Source: derived here from the conditional Jensen inequality: T. Hytönen, J. van Neerven, M. Veraar
and L. Weis, *Analysis in Banach spaces*, A Series of Modern Surveys in Mathematics, Springer Cham,
2016 (not read; unverified). Background: H. O. Hartley and H. A. David, *Universal Bounds for Mean
Range and Extreme Observation*, Annals of Mathematical Statistics, 1954 (not read; unverified). -/
theorem integral_sup'_condExp_le [NeZero n] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (Y : Fin n → Ω → ℝ) (hY : ∀ i, Integrable (Y i) μ) :
    ∫ ω, univ.sup' univ_nonempty (fun i ↦ μ[Y i | m] ω) ∂μ ≤
      ∫ ω, univ.sup' univ_nonempty (fun i ↦ Y i ω) ∂μ := by
  -- The vector of the variables and the maximum of the coordinates, a convex function.
  set F : Ω → Fin n → ℝ := fun ω i ↦ Y i ω
  set φ : (Fin n → ℝ) → ℝ := fun v ↦ univ.sup' univ_nonempty v
  have hF : Integrable F μ := Integrable.of_eval hY
  have hφ : ConvexOn ℝ Set.univ φ := by
    have e : φ = univ.sup' univ_nonempty fun i (v : Fin n → ℝ) ↦ v i := by
      funext v; simp only [φ, Finset.sup'_apply]
    rw [e]
    exact Finset.sup'_induction _ _ (p := fun g ↦ ConvexOn ℝ Set.univ g)
      (fun g hg g' hg' ↦ hg.sup hg') fun i _ ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).convexOn convex_univ
  have hφF : Integrable (φ ∘ F) μ := integrable_sup' Y hY
  -- Conditional Jensen inequality for the maximum.
  have hJ := hφ.map_condExp_le_of_finiteDimensional hm hF hφF
  -- The coordinates of the conditional expectation of the vector.
  have hcoord : ∀ i, (fun ω ↦ μ[F | m] ω i) =ᵐ[μ] μ[Y i | m] := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp_condExp_comm hF
  have hall : ∀ᵐ ω ∂μ, ∀ i, μ[F | m] ω i = μ[Y i | m] ω := ae_all_iff.2 hcoord
  calc ∫ ω, univ.sup' univ_nonempty (fun i ↦ μ[Y i | m] ω) ∂μ ≤ ∫ ω, μ[φ ∘ F | m] ω ∂μ := by
        refine integral_mono_ae (integrable_sup' _ fun i ↦ integrable_condExp) integrable_condExp
          ?_
        filter_upwards [hJ, hall] with ω hω hω'
        have e : univ.sup' univ_nonempty (fun i ↦ μ[Y i | m] ω) = φ (μ[F | m] ω) := by
          simp only [φ, hω']
        rw [e]; exact hω
    _ = ∫ ω, univ.sup' univ_nonempty (fun i ↦ Y i ω) ∂μ := integral_condExp hm

/-! ### Choices measurable for the σ-algebra -/

-- The value at a chosen index is the sum over the indices of the value on the event of each
-- choice.
private theorem choose_eq_sum_indicator (Z : Fin n → Ω → ℝ) (J : Ω → Fin n) :
    (fun ω ↦ Z (J ω) ω) = fun ω ↦ ∑ i, (J ⁻¹' {i}).indicator (Z i) ω := by
  funext ω
  rw [Finset.sum_eq_single (J ω)]
  · simp [Set.indicator_of_mem]
  · intro b _ hb
    exact Set.indicator_of_notMem (fun h ↦ hb (by simpa using h.symm)) _
  · simp

-- The integral of the value at a chosen index, for integrable values and measurable events of
-- choice: it is integrable, and its integral is the sum of the integrals over these events.
private theorem integral_choose_eq_sum (Z : Fin n → Ω → ℝ) (hZ : ∀ i, Integrable (Z i) μ)
    {J : Ω → Fin n} (hJ : ∀ i, MeasurableSet (J ⁻¹' {i})) :
    Integrable (fun ω ↦ Z (J ω) ω) μ ∧
    ∫ ω, Z (J ω) ω ∂μ = ∑ i, ∫ ω in J ⁻¹' {i}, Z i ω ∂μ := by
  rw [choose_eq_sum_indicator Z J]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hZ i).indicator (hJ i), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hZ i).indicator (hJ i)]
  exact sum_congr rfl fun i _ ↦ integral_indicator (hJ i)

/-- **A choice of a random variable that is measurable for a σ-algebra earns the conditional
expectation of the chosen variable, so at most the expected maximum of the conditional expectations,
and this maximum is attained by such a choice.** Let $\mu$ be a measure on a set $\Omega$ and
$\mathcal{G}$ a sub-σ-algebra on whose sets $\mu$ is σ-finite, for example when $\mu$ is a
probability measure. Let $n \ge 1$ and let $Y_1, \dots, Y_n$ be integrable real random variables on
$\Omega$; they may depend on each other in any way. Let $X_i = \mathbb{E}[Y_i \mid \mathcal{G}]$ be
the conditional expectation of $Y_i$ given $\mathcal{G}$, a fixed $\mathcal{G}$-measurable version,
and write $\mathbb{E}$ for the integral against $\mu$. A $\mathcal{G}$-measurable choice is a
$\mathcal{G}$-measurable map $J$ from $\Omega$ to the indices, and $Y_J$, $X_J$ are the random
variables $\omega \mapsto Y_{J(\omega)}(\omega)$ and $\omega \mapsto X_{J(\omega)}(\omega)$.

1. For every $\mathcal{G}$-measurable choice $J$: $\mathbb{E}\, Y_J = \mathbb{E}\, X_J$ and
   $\mathbb{E}\, X_J \le \mathbb{E} \max_i X_i$.
2. Some $\mathcal{G}$-measurable choice $J$ satisfies $X_J(\omega) = \max_i X_i(\omega)$ for every
   $\omega$.
3. Every such choice gives $\mathbb{E}\, Y_J = \mathbb{E} \max_i X_i$.

For best-of-n selection, a judge that chooses an answer from what it sees gains nothing from a
spread of the qualities around what it sees.

Source: derived here. Background: H. O. Hartley and H. A. David, *Universal Bounds for Mean Range
and Extreme Observation*, Annals of Mathematical Statistics, 1954 (not read; unverified). -/
theorem integral_choice_eq_integral_condExp [NeZero n] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (Y : Fin n → Ω → ℝ) (hY : ∀ i, Integrable (Y i) μ) :
    (∀ J : Ω → Fin n, Measurable[m] J →
      ∫ ω, Y (J ω) ω ∂μ = ∫ ω, μ[Y (J ω) | m] ω ∂μ ∧
      ∫ ω, μ[Y (J ω) | m] ω ∂μ ≤ ∫ ω, univ.sup' univ_nonempty (fun i ↦ μ[Y i | m] ω) ∂μ) ∧
    (∃ J : Ω → Fin n, Measurable[m] J ∧ ∀ ω i, μ[Y i | m] ω ≤ μ[Y (J ω) | m] ω) ∧
    ∀ J : Ω → Fin n, Measurable[m] J → (∀ ω i, μ[Y i | m] ω ≤ μ[Y (J ω) | m] ω) →
      ∫ ω, Y (J ω) ω ∂μ = ∫ ω, univ.sup' univ_nonempty (fun i ↦ μ[Y i | m] ω) ∂μ := by
  have hX : ∀ i, Integrable (μ[Y i | m]) μ := fun i ↦ integrable_condExp
  -- The identity for an `m`-measurable choice.
  have hid : ∀ J : Ω → Fin n, Measurable[m] J →
      ∫ ω, Y (J ω) ω ∂μ = ∫ ω, μ[Y (J ω) | m] ω ∂μ := by
    intro J hJ
    have hJm : ∀ i, MeasurableSet[m] (J ⁻¹' {i}) := fun i ↦ hJ (measurableSet_singleton i)
    have hJ0 : ∀ i, MeasurableSet (J ⁻¹' {i}) := fun i ↦ hm _ (hJm i)
    rw [(integral_choose_eq_sum Y hY hJ0).2,
      (integral_choose_eq_sum (fun i ↦ μ[Y i | m]) hX hJ0).2]
    exact sum_congr rfl fun i _ ↦ (setIntegral_condExp hm (hY i) (hJm i)).symm
  have hle : ∀ J : Ω → Fin n, Measurable[m] J →
      ∫ ω, μ[Y (J ω) | m] ω ∂μ ≤ ∫ ω, univ.sup' univ_nonempty (fun i ↦ μ[Y i | m] ω) ∂μ := by
    intro J hJ
    have hJ0 : ∀ i, MeasurableSet (J ⁻¹' {i}) := fun i ↦ hm _ (hJ (measurableSet_singleton i))
    exact integral_mono (integral_choose_eq_sum (fun i ↦ μ[Y i | m]) hX hJ0).1
      (integrable_sup' _ hX) fun ω ↦ le_sup' (fun i ↦ μ[Y i | m] ω) (mem_univ (J ω))
  refine ⟨fun J hJ ↦ ⟨hid J hJ, hle J hJ⟩, ?_, fun J hJ hmax ↦ ?_⟩
  · -- A measurable choice of a minimizer of the shortfalls `max_j X_j - X_i`.
    have hXm : ∀ i, Measurable[m] (μ[Y i | m]) := fun i ↦ stronglyMeasurable_condExp.measurable
    have hsupm : Measurable[m] fun ω ↦ univ.sup' univ_nonempty fun i ↦ μ[Y i | m] ω := by
      have e : (fun ω ↦ univ.sup' univ_nonempty fun i ↦ μ[Y i | m] ω) =
          univ.sup' univ_nonempty fun i ↦ μ[Y i | m] := by
        funext ω; rw [Finset.sup'_apply]
      rw [e]
      exact Finset.sup'_induction _ _ (p := fun g ↦ Measurable[m] g)
        (fun g hg g' hg' ↦ hg.sup hg') fun i _ ↦ hXm i
    obtain ⟨J, hJ, hmin⟩ := @exists_measurable_argmin Ω m (Fin n) _ _
      (fun i ω ↦ ENNReal.ofReal ((univ.sup' univ_nonempty fun j ↦ μ[Y j | m] ω) - μ[Y i | m] ω))
      fun i ↦ ENNReal.measurable_ofReal.comp (hsupm.sub (hXm i))
    refine ⟨J, @measurable_to_countable' (Fin n) Ω _ _ m _ hJ, fun ω i ↦ ?_⟩
    -- A maximizing index has shortfall `0`, so the chosen one too.
    obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty fun j ↦ μ[Y j | m] ω
    have h0 := hmin ω k
    rw [← hk, sub_self, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
      sub_nonpos, hk] at h0
    exact (le_sup' (fun j ↦ μ[Y j | m] ω) (mem_univ i)).trans (hk ▸ h0)
  · rw [hid J hJ]
    congr 1
    funext ω
    exact le_antisymm (le_sup' (fun i ↦ μ[Y i | m] ω) (mem_univ (J ω)))
      (sup'_le _ _ fun i _ ↦ hmax ω i)

/-! ### Two random variables -/

-- The larger of two numbers is their mean plus half their distance, from `max - min = |a - b|`
-- and `min + max = a + b`.
private theorem max_eq_half (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  have h1 := max_sub_min_eq_abs' a b
  have h2 := min_add_max a b
  linarith

/-- **The expected maximum of two random variables is the mean of their expectations plus half of
their mean absolute difference.** Let $\mu$ be a measure, write $\mathbb{E}$ for the integral
against $\mu$, and let $X_1, X_2$ be integrable real random variables, which may depend on each
other in any way.

1. $\mathbb{E} \max(X_1, X_2) = (\mathbb{E} X_1 + \mathbb{E} X_2)/2 + \mathbb{E}|X_1 - X_2|/2$.
2. If $\mathbb{E} X_1 = \mathbb{E} X_2 = c$, then
   $\mathbb{E} \max(X_1, X_2) = c + \mathbb{E}|X_1 - X_2|/2$.

For best-of-two selection with qualities of the same mean, the gain of selection is half the mean
absolute difference of the qualities.

Source: derived here. Background: H. O. Hartley and H. A. David, *Universal Bounds for Mean Range
and Extreme Observation*, Annals of Mathematical Statistics, 1954 (not read; unverified). -/
theorem integral_max_eq_add_integral_abs {X₁ X₂ : Ω → ℝ} (h₁ : Integrable X₁ μ)
    (h₂ : Integrable X₂ μ) :
    ∫ ω, max (X₁ ω) (X₂ ω) ∂μ =
      (∫ ω, X₁ ω ∂μ + ∫ ω, X₂ ω ∂μ) / 2 + (∫ ω, |X₁ ω - X₂ ω| ∂μ) / 2 ∧
    ∀ c : ℝ, ∫ ω, X₁ ω ∂μ = c → ∫ ω, X₂ ω ∂μ = c →
      ∫ ω, max (X₁ ω) (X₂ ω) ∂μ = c + (∫ ω, |X₁ ω - X₂ ω| ∂μ) / 2 := by
  have h : ∫ ω, max (X₁ ω) (X₂ ω) ∂μ =
      (∫ ω, X₁ ω ∂μ + ∫ ω, X₂ ω ∂μ) / 2 + (∫ ω, |X₁ ω - X₂ ω| ∂μ) / 2 := by
    simp only [max_eq_half]
    have ha : Integrable (fun ω ↦ (X₁ ω + X₂ ω) / 2) μ := (h₁.add h₂).div_const 2
    have hb : Integrable (fun ω ↦ |X₁ ω - X₂ ω| / 2) μ := (h₁.sub h₂).abs.div_const 2
    rw [integral_add ha hb, integral_div, integral_div, integral_add h₁ h₂]
  refine ⟨h, fun c hc₁ hc₂ ↦ ?_⟩
  rw [h, hc₁, hc₂]
  ring

/-! ### Variables with a common mean -/

-- The largest of `n ≥ 1` numbers exceeds their mean by at most the square root of `(n - 1) / n`
-- times the sum of the squared deviations from the mean.
private theorem sup'_sub_sampleMean_le [NeZero n] (x : Fin n → ℝ) :
    univ.sup' univ_nonempty x - sampleMean x ≤
      √(((n : ℝ) - 1) / n * ∑ i, (x i - sampleMean x) ^ 2) := by
  set xb := sampleMean x
  set d : Fin n → ℝ := fun i ↦ x i - xb
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty x
  rw [hk]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- The deviation of `k` is minus the sum of the other deviations.
  have hsum : ∑ i, d i = 0 := by simpa [d] using sum_sub_sampleMean x
  have hdk : d k = -∑ i ∈ univ.erase k, d i := by
    rw [← add_sum_erase _ _ (mem_univ k)] at hsum; linarith
  have hcs : (∑ i ∈ univ.erase k, d i) ^ 2 ≤ ((n : ℝ) - 1) * ∑ i ∈ univ.erase k, d i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ.erase k) (f := d)
    rwa [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)), Nat.cast_one] at h
  have hS : ∑ i, d i ^ 2 = d k ^ 2 + ∑ i ∈ univ.erase k, d i ^ 2 :=
    (add_sum_erase _ _ (mem_univ k)).symm
  have hk2 : d k ^ 2 = (∑ i ∈ univ.erase k, d i) ^ 2 := by rw [hdk, neg_sq]
  have hsq : d k ^ 2 ≤ ((n : ℝ) - 1) / n * ∑ i, d i ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn, hS]
    nlinarith
  exact (le_abs_self (d k)).trans (Real.abs_le_sqrt hsq)

-- Jensen's inequality for the square root: for an integrable `Z ≥ 0`, `√Z` is integrable and
-- `E √Z ≤ √(E Z)`.
private theorem integral_sqrt_le [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (h0 : ∀ ω, 0 ≤ Z ω) :
    Integrable (fun ω ↦ √(Z ω)) μ ∧ ∫ ω, √(Z ω) ∂μ ≤ √(∫ ω, Z ω ∂μ) := by
  have hint : Integrable (fun ω ↦ √(Z ω)) μ := by
    refine ((integrable_const 1).add hZ).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [Real.sqrt_nonneg (Z ω), Real.sq_sqrt (h0 ω), sq_nonneg (√(Z ω) - 1 / 2)]
  exact ⟨hint, Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici (ae_of_all _ h0) hZ hint⟩

/-- **The expected maximum of n square-integrable random variables with the same mean exceeds this
mean by at most √((n − 1)/n · V) for any dependence, by at most ((n − 1)/n)√V when they are pairwise
uncorrelated, and by at most σ(n − 1)/√n when they are pairwise uncorrelated with a common variance
σ².** Let $\mu$ be a probability measure, $n \ge 1$, and $X_1, \dots, X_n$ square-integrable real
random variables with the same mean $c$, and let
$V = \operatorname{Var} X_1 + \dots + \operatorname{Var} X_n$. They are pairwise uncorrelated when
$\operatorname{Cov}(X_i, X_j) = 0$ for all $i \ne j$.

1. For any dependence between them: $\mathbb{E} \max_i X_i \le c + \sqrt{(n - 1) V / n}$.
2. If they are pairwise uncorrelated: $\mathbb{E} \max_i X_i \le c + ((n - 1)/n) \sqrt{V}$.
3. If they are pairwise uncorrelated and all have the variance $\sigma^2$, with $\sigma \ge 0$:
   $\mathbb{E} \max_i X_i \le c + \sigma (n - 1)/\sqrt{n}$.

For best-of-n selection, these bound the gain of keeping the best of $n$ answers whose qualities
have the same mean.

Source: derived here. Background: H. O. Hartley and H. A. David, *Universal Bounds for Mean Range
and Extreme Observation*, Annals of Mathematical Statistics, 1954 (not read; unverified). -/
theorem integral_sup'_le_add_sqrt [NeZero n] [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (c : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = c) :
    ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ ≤
        c + √(((n : ℝ) - 1) / n * ∑ i, Var[X i; μ]) ∧
    ((∀ i j, i ≠ j → cov[X i, X j; μ] = 0) →
      ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ ≤
        c + ((n : ℝ) - 1) / n * √(∑ i, Var[X i; μ])) ∧
    ((∀ i j, i ≠ j → cov[X i, X j; μ] = 0) → ∀ σ : ℝ, 0 ≤ σ → (∀ i, Var[X i; μ] = σ ^ 2) →
      ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ ≤ c + σ * ((n : ℝ) - 1) / √n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set a : ℝ := ((n : ℝ) - 1) / n with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hn.le
  have hXi : ∀ i, Integrable (X i) μ := fun i ↦ (hX i).integrable one_le_two
  -- The mean of the variables and the sum of the squared deviations from it.
  set xb : Ω → ℝ := fun ω ↦ sampleMean fun i ↦ X i ω with hxb
  have hxb' : ∀ ω, xb ω = (∑ i, X i ω) / n := fun ω ↦ by
    rw [hxb]; simp only [sampleMean_eq_sum_div, Fintype.card_fin]
  set S : Ω → ℝ := fun ω ↦ ∑ i, (X i ω - xb ω) ^ 2 with hS
  have hxbL : MemLp xb 2 μ := by
    have : xb = fun ω ↦ (n : ℝ)⁻¹ * ∑ i, X i ω := funext fun ω ↦ by
      rw [hxb' ω, div_eq_inv_mul]
    rw [this]
    exact (memLp_finsetSum univ fun i _ ↦ hX i).const_mul _
  have hxbi : Integrable xb μ := hxbL.integrable one_le_two
  have hxbm : ∫ ω, xb ω ∂μ = c := by
    simp only [hxb', integral_div, integral_finsetSum _ fun i _ ↦ hXi i, hmean, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hdev : ∀ i, MemLp (fun ω ↦ X i ω - xb ω) 2 μ := fun i ↦ (hX i).sub hxbL
  have hSi : Integrable S μ :=
    integrable_finsetSum _ fun i _ ↦ (hdev i).integrable_sq
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω ↦ sum_nonneg fun i _ ↦ sq_nonneg _
  have hsup := integrable_sup' X hXi
  -- The expected maximum exceeds `c` by at most `√(a E S)`.
  have hkey : ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ ≤ c + √(a * ∫ ω, S ω ∂μ) := by
    obtain ⟨hsq, h2⟩ := integral_sqrt_le (hSi.const_mul a) fun ω ↦ mul_nonneg ha0 (hS0 ω)
    have h1 : ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ - c ≤ ∫ ω, √(a * S ω) ∂μ := by
      rw [← hxbm, ← integral_sub hsup hxbi]
      exact integral_mono (hsup.sub hxbi) hsq fun ω ↦ sup'_sub_sampleMean_le _
    rw [integral_const_mul] at h2
    linarith
  -- The expected sum of squared deviations.
  have hsq_i : ∀ i, Integrable (fun ω ↦ (X i ω - c) ^ 2) μ := fun i ↦
    ((hX i).sub (memLp_const c)).integrable_sq
  have hvar : ∀ i, Var[X i; μ] = ∫ ω, (X i ω - c) ^ 2 ∂μ := fun i ↦ by
    rw [variance_eq_integral (hXi i).aemeasurable, hmean]
  have hmeansq : Integrable (fun ω ↦ (n : ℝ) * (xb ω - c) ^ 2) μ :=
    (hxbL.sub (memLp_const c)).integrable_sq.const_mul _
  have hES : ∫ ω, S ω ∂μ = ∑ i, Var[X i; μ] - ∫ ω, (n : ℝ) * (xb ω - c) ^ 2 ∂μ := by
    have hdec : ∀ ω, S ω = ∑ i, (X i ω - c) ^ 2 - n * (xb ω - c) ^ 2 := fun ω ↦ by
      have h := sum_sq_sub_eq_sum_sq_sub_sampleMean_add (fun i ↦ X i ω) c
      rw [Fintype.card_fin] at h
      simp only [hS, hxb]
      linarith
    simp only [hdec]
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hsq_i i) hmeansq,
      integral_finsetSum _ fun i _ ↦ hsq_i i]
    simp only [hvar]
  have hVnn : 0 ≤ ∑ i, Var[X i; μ] := sum_nonneg fun i _ ↦ variance_nonneg _ _
  -- For uncorrelated variables, `E S = a ∑ Var X_i`.
  have hESind : (∀ i j, i ≠ j → cov[X i, X j; μ] = 0) →
      ∫ ω, S ω ∂μ = a * ∑ i, Var[X i; μ] := by
    intro hind
    have hsumV : Var[∑ i ∈ univ, X i; μ] = ∑ i, Var[X i; μ] := by
      rw [variance_sum hX]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hind i j (Ne.symm hji)) (by simp),
        covariance_self (hXi i).aemeasurable]
    have hfun : (∑ i ∈ univ, X i) = fun ω ↦ ∑ i, X i ω := by
      funext ω; rw [Finset.sum_apply]
    have hsumi : Integrable (fun ω ↦ ∑ i, X i ω) μ := integrable_finsetSum _ fun i _ ↦ hXi i
    have hsummean : ∫ ω, ∑ i, X i ω ∂μ = n * c := by
      rw [integral_finsetSum _ fun i _ ↦ hXi i]
      simp [hmean]
    have hVsum : Var[∑ i ∈ univ, X i; μ] = ∫ ω, (∑ i, X i ω - n * c) ^ 2 ∂μ := by
      rw [hfun, variance_eq_integral hsumi.aemeasurable, hsummean]
    have hpt : ∀ ω, (n : ℝ) * (xb ω - c) ^ 2 = (∑ i, X i ω - n * c) ^ 2 / n := fun ω ↦ by
      rw [hxb' ω]; field_simp
    have hmid : ∫ ω, (n : ℝ) * (xb ω - c) ^ 2 ∂μ = (∑ i, Var[X i; μ]) / n := by
      simp only [hpt]
      rw [integral_div, ← hVsum, hsumV]
    rw [hES, hmid, ha]
    field_simp
  refine ⟨?_, fun hind ↦ ?_, fun hind σ hσ hσV ↦ ?_⟩
  · -- Any dependence: `E S ≤ ∑ Var X_i`.
    have hle : ∫ ω, S ω ∂μ ≤ ∑ i, Var[X i; μ] := by
      rw [hES]
      have : 0 ≤ ∫ ω, (n : ℝ) * (xb ω - c) ^ 2 ∂μ :=
        integral_nonneg fun ω ↦ mul_nonneg hn.le (sq_nonneg _)
      linarith
    exact hkey.trans (by
      have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle ha0)
      linarith)
  · rw [hESind hind, ← mul_assoc, Real.sqrt_mul (mul_nonneg ha0 ha0),
      Real.sqrt_mul_self ha0] at hkey
    exact hkey
  · have hsumσ : ∑ i, Var[X i; μ] = n * σ ^ 2 := by simp [hσV]
    rw [hESind hind, hsumσ, ← mul_assoc, Real.sqrt_mul (mul_nonneg ha0 ha0),
      Real.sqrt_mul_self ha0, Real.sqrt_mul hn.le, Real.sqrt_sq hσ] at hkey
    have hsn : (0 : ℝ) < √n := Real.sqrt_pos.2 hn
    have hss : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn.le
    have e : c + (n - 1) / n * (√n * σ) = c + σ * (n - 1) / √n := by
      field_simp
      linear_combination ((n : ℝ) - 1) * σ * hss
    rw [ha] at hkey
    linarith

/-! ### The bounds are attained -/

-- Integrals under the uniform law on the `2n` points of `Fin n × Bool`.
private theorem integral_uniformOn (f : Fin n × Bool → ℝ) :
    ∫ x, f x ∂(uniformOn (Set.univ : Set (Fin n × Bool))) =
      (∑ j, (f (j, true) + f (j, false))) / (2 * n) := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.sum_bool, smul_eq_mul, ← mul_sum,
    ENNReal.toReal_div, ENNReal.toReal_one, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  ring

/-- **For every number $n$ of random variables with the same mean, the expected maximum can exceed
the mean by $\sqrt{(n - 1) V / n}$, and by $((n - 1)/n) \sqrt{V}$ when they are pairwise
uncorrelated, with $V$ the sum of their variances.** Let $n \ge 1$, let $c$ be a real number and
let $s, \sigma \ge 0$. There are a probability measure on the $2n$ pairs $(j, b)$, with $j$ one of
$n$ indices and $b$ true or false, and real random variables $X_1, \dots, X_n$ and
$Z_1, \dots, Z_n$ on these pairs with the following properties.

1. The $X_i$ are square integrable with mean $c$ and variance $s^2 (n - 1)$, and their expected
   maximum is $c + \sqrt{(n - 1) V / n}$, with $V$ the sum of their variances.
2. The $Z_i$ are square integrable and pairwise uncorrelated, with mean $c$ and variance $\sigma^2$,
   and their expected maximum is $c + ((n - 1)/n) \sqrt{V}$, with $V$ the sum of their variances,
   and also $c + \sigma (n - 1)/\sqrt{n}$.

For best-of-n selection, this is the gain of keeping the best of $n$ answers whose qualities are
the $X_i$, or the $Z_i$.

Source: derived here. Background: H. O. Hartley and H. A. David, *Universal Bounds for Mean Range
and Extreme Observation*, Annals of Mathematical Statistics, 1954 (not read; unverified). -/
theorem exists_integral_sup'_eq (n : ℕ) [NeZero n] (c s σ : ℝ) (hs : 0 ≤ s) (hσ : 0 ≤ σ) :
    ∃ (μ : Measure (Fin n × Bool)) (X Z : Fin n → Fin n × Bool → ℝ), IsProbabilityMeasure μ ∧
      (∀ i, MemLp (X i) 2 μ) ∧ (∀ i, ∫ ω, X i ω ∂μ = c) ∧ (∀ i, Var[X i; μ] = s ^ 2 * (n - 1)) ∧
      ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ =
        c + √(((n : ℝ) - 1) / n * ∑ i, Var[X i; μ]) ∧
      (∀ i, MemLp (Z i) 2 μ) ∧ (∀ i, ∫ ω, Z i ω ∂μ = c) ∧
      (∀ i j, i ≠ j → cov[Z i, Z j; μ] = 0) ∧ (∀ i, Var[Z i; μ] = σ ^ 2) ∧
      ∫ ω, univ.sup' univ_nonempty (fun i ↦ Z i ω) ∂μ =
        c + ((n : ℝ) - 1) / n * √(∑ i, Var[Z i; μ]) ∧
      ∫ ω, univ.sup' univ_nonempty (fun i ↦ Z i ω) ∂μ = c + σ * ((n : ℝ) - 1) / √n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hsn : (0 : ℝ) < √n := Real.sqrt_pos.2 hn
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
  set μ : Measure (Fin n × Bool) := uniformOn Set.univ
  -- The indicator `δ i j` of `j = i`, the sign `w b` and the scale `t = σ / √n`; the first
  -- coordinate plays the uniform index `J` and the second the fair sign `W`.
  set δ : Fin n → Fin n → ℝ := fun i j ↦ if j = i then 1 else 0 with hδ
  set w : Bool → ℝ := fun b ↦ if b then 1 else -1 with hw
  set t : ℝ := σ / √n with ht
  have ht0 : 0 ≤ t := div_nonneg hσ hsn.le
  set X : Fin n → Fin n × Bool → ℝ := fun i ω ↦ c + s * (n * δ i ω.1 - 1) with hX
  set Z : Fin n → Fin n × Bool → ℝ := fun i ω ↦ c + t * (w ω.2 + (n * δ i ω.1 - 1)) with hZ
  have h1 : ∀ i, ∑ j, δ i j = 1 := fun i ↦ by simp [hδ]
  have h2 : ∀ i j, δ i j ^ 2 = δ i j := fun i j ↦ by simp only [hδ]; split_ifs <;> norm_num
  have h3 : ∀ i k, i ≠ k → ∑ j, δ i j * δ k j = 0 := fun i k h ↦ sum_eq_zero fun j _ ↦ by
    simp only [hδ]; by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  have hint : ∀ f : Fin n × Bool → ℝ, ∫ x, f x ∂μ = (∑ j, (f (j, true) + f (j, false))) / (2 * n) :=
    integral_uniformOn
  have hmX : ∀ i, ∫ ω, X i ω ∂μ = c := fun i ↦ by
    rw [hint]
    have : ∀ j, X i (j, true) + X i (j, false) = 2 * c - 2 * s + 2 * s * n * δ i j := fun j ↦ by
      simp only [hX]; ring
    simp only [this, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring
  have hmZ : ∀ i, ∫ ω, Z i ω ∂μ = c := fun i ↦ by
    rw [hint]
    have : ∀ j, Z i (j, true) + Z i (j, false) = 2 * c - 2 * t + 2 * t * n * δ i j := fun j ↦ by
      simp only [hZ, hw]; norm_num; ring
    simp only [this, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring
  have hmeas : ∀ f : Fin n × Bool → ℝ, MemLp f 2 μ := fun f ↦ MemLp.of_discrete
  have hvX : ∀ i, Var[X i; μ] = s ^ 2 * (n - 1) := fun i ↦ by
    rw [variance_eq_integral (hmeas _).aemeasurable, hmX, hint]
    have : ∀ j, (X i (j, true) - c) ^ 2 + (X i (j, false) - c) ^ 2 =
        2 * s ^ 2 + 2 * s ^ 2 * (n ^ 2 - 2 * n) * δ i j := fun j ↦ by
      simp only [hX]; linear_combination 2 * s ^ 2 * n ^ 2 * h2 i j
    simp only [this, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp; ring
  have hvZ : ∀ i, Var[Z i; μ] = σ ^ 2 := fun i ↦ by
    rw [variance_eq_integral (hmeas _).aemeasurable, hmZ, hint]
    have : ∀ j, (Z i (j, true) - c) ^ 2 + (Z i (j, false) - c) ^ 2 =
        4 * t ^ 2 + 2 * t ^ 2 * (n ^ 2 - 2 * n) * δ i j := fun j ↦ by
      simp only [hZ, hw]; norm_num; linear_combination 2 * t ^ 2 * n ^ 2 * h2 i j
    simp only [this, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ht, div_pow, hss]
    field_simp; ring
  have hcZ : ∀ i k, i ≠ k → cov[Z i, Z k; μ] = 0 := fun i k hik ↦ by
    rw [covariance, hmZ, hmZ, hint]
    have : ∀ j, (Z i (j, true) - c) * (Z k (j, true) - c) +
        (Z i (j, false) - c) * (Z k (j, false) - c) =
        2 * t ^ 2 * n ^ 2 * (δ i j * δ k j) - 2 * t ^ 2 * n * δ i j - 2 * t ^ 2 * n * δ k j +
          4 * t ^ 2 := fun j ↦ by
      simp only [hZ, hw]; norm_num; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h3 i k hik, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  -- A maximum over the indices with a known largest value.
  have hsup : ∀ (v : Fin n → ℝ) (j : Fin n) (a : ℝ), v j = a → (∀ i, v i ≤ a) →
      univ.sup' univ_nonempty v = a := fun v j a hj hle ↦
    le_antisymm (sup'_le _ _ fun i _ ↦ hle i) (hj ▸ le_sup' v (mem_univ j))
  have hδle : ∀ i j, δ i j ≤ 1 := fun i j ↦ by simp only [hδ]; split_ifs <;> norm_num
  have hδj : ∀ j, δ j j = 1 := fun j ↦ by simp [hδ]
  have hsX : ∀ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) = c + s * (n - 1) := fun ω ↦
    hsup _ ω.1 _ (by simp only [hX, hδj]; ring) fun i ↦ by
      simp only [hX]
      have := mul_le_mul_of_nonneg_left (by nlinarith [hδle i ω.1] :
        (n : ℝ) * δ i ω.1 - 1 ≤ n - 1) hs
      linarith
  have hsZ : ∀ ω, univ.sup' univ_nonempty (fun i ↦ Z i ω) = c + t * (w ω.2 + (n - 1)) :=
    fun ω ↦ hsup _ ω.1 _ (by simp only [hZ, hδj]; ring) fun i ↦ by
      simp only [hZ]
      have := mul_le_mul_of_nonneg_left (by nlinarith [hδle i ω.1] :
        w ω.2 + ((n : ℝ) * δ i ω.1 - 1) ≤ w ω.2 + (n - 1)) ht0
      linarith
  have hEX : ∫ ω, univ.sup' univ_nonempty (fun i ↦ X i ω) ∂μ = c + s * (n - 1) := by
    simp only [hsX, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hEZ : ∫ ω, univ.sup' univ_nonempty (fun i ↦ Z i ω) ∂μ = c + t * (n - 1) := by
    rw [hint]
    simp only [hsZ, hw]
    norm_num
    field_simp; ring
  have hVX : ((n : ℝ) - 1) / n * ∑ i, Var[X i; μ] = (s * (n - 1)) ^ 2 := by
    simp only [hvX, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hVZ : ∑ i, Var[Z i; μ] = n * σ ^ 2 := by
    simp only [hvZ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEZ' : c + t * (n - 1) = c + σ * ((n : ℝ) - 1) / √n := by rw [ht]; ring
  refine ⟨μ, X, Z, inferInstance, fun i ↦ hmeas _, hmX, hvX, ?_, fun i ↦ hmeas _, hmZ, hcZ, hvZ,
    ?_, ?_⟩
  · rw [hEX, hVX, Real.sqrt_sq (mul_nonneg hs (by linarith))]
  · rw [hEZ, hVZ, Real.sqrt_mul hn.le, Real.sqrt_sq hσ, hEZ']
    field_simp
    linear_combination -σ * ((n : ℝ) - 1) * hss
  · rw [hEZ, hEZ']

end MathlibExt.Probability.ExpectedMaximum
