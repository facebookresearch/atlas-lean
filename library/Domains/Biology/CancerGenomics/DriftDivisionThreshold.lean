/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.BranchingProcess.Binary
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extinction threshold of tumour cell lineages under therapy

A tumour cell lives for a random cycle length `τ ≥ 0` with law `μ`, and therapy kills it at a
constant rate `m ≥ 0`. A cell that survives its cycle, which it does with probability
`e^{-m τ}`, divides into two cells. With independent cycle lengths, along a lineage the cells
therefore form a Galton–Watson process whose offspring number is `0` or `2`, with mean
`⟨a⟩ = 2 ℒμ(m)`, where `ℒμ(m) = ∫ e^{-m τ} dμ(τ)` is the Laplace transform of the cycle-length
law. For a cycle length that is almost surely positive, `m ↦ 2 ℒμ(m)` is continuous and strictly
decreasing on `[0, ∞)`, equals `2` at `m = 0` and tends to `0`, so there is a unique extinction
threshold `m_* > 0` with `2 ℒμ(m_*) = 1`. The lineages are subcritical, critical or
supercritical according as `m > m_*`, `m = m_*` or `m < m_*`, and extinction is almost sure
exactly when `m ≥ m_*`.

## Conventions

* The cycle-length law is any probability measure `μ` on `ℝ` with `μ (Iic 0) = 0`: the cycle
  length is almost surely positive. A cycle-length density `g` on `[0, ∞)` gives such a law,
  `volume.withDensity g`; the deterministic cycle length `τ > 0` is `Measure.dirac τ`.
* Death rates are real numbers; the statements about the model assume `0 ≤ m`. The Laplace
  transform is a Bochner integral, which is `0` when not integrable; for `0 ≤ m` the integrand is
  bounded by `1` almost surely, so this convention never applies there.
* Gamma laws use Mathlib's rate parametrization: shape `k` and scale `θ` is
  `gammaMeasure k θ⁻¹`, with density `τ^(k-1) e^{-τ/θ} / (θ^k Γ(k))` on `[0, ∞)`; the
  exponential law of rate `λ` is `expMeasure λ = gammaMeasure 1 λ`.

## Main definitions

* `cycleLaplace μ m`: the Laplace transform `ℒμ(m) = ∫ e^{-m τ} dμ(τ)`.
* `meanOffspring μ m`: the mean offspring number `2 ℒμ(m)` of a lineage.
* `extinctionThreshold μ`: the threshold `m_*`.
* `lineageOffspring μ m`: the offspring law `(1 - ℒμ(m)) δ₀ + ℒμ(m) δ₂` of a lineage, the
  binary law `binaryOffspring (ℒμ(m))` of `MathlibExt.Probability.BranchingProcess.Binary`.

## Main results

* `meanOffspring_zero`, `strictAntiOn_meanOffspring`, `continuousOn_meanOffspring`,
  `tendsto_meanOffspring_atTop`: the shape of `m ↦ 2 ℒμ(m)`.
* `existsUnique_meanOffspring_eq_one`, `meanOffspring_extinctionThreshold`,
  `extinctionThreshold_pos`, `extinctionThreshold_eq_iff`: existence, uniqueness and positivity
  of the threshold.
* `extinctionThreshold_lt_iff`, `lt_extinctionThreshold_iff`, `extinctionThreshold_le_iff`: the
  three regimes.
* `cycleLaplace_gammaMeasure`, `extinctionThreshold_gammaMeasure`,
  `extinctionThreshold_expMeasure`, `extinctionThreshold_dirac`: closed forms for Gamma,
  exponential and deterministic cycle lengths.
* `mean_lineageOffspring`, `extinctionProb_lineageOffspring_eq_one_iff`: the lineage process has
  mean `2 ℒμ(m)`, and it dies out almost surely iff `m ≥ m_*`, from the binary-law results
  `mean_binaryOffspring` and `extinctionProb_binaryOffspring_eq_one_iff`.

## References

* Y. Kozitsky and K. Pilorz, *Modeling tumor growth: a simple individual-based model and its
  analysis*, arXiv:2003.09342 (2020), Section 2.2 and Section 3.1, Eqs. (2.1)–(2.3) and
  (3.1)–(3.7). <https://arxiv.org/abs/2003.09342>
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory MathlibExt.Probability.GaltonWatson
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionThreshold

/-- **Laplace transform of the cycle-length law.** For a law $\mu$ of the cycle length $\tau$
of a tumour cell and a death rate $m$, the real number
$\mathcal L\mu(m) = \int e^{-m\tau}\,d\mu(\tau)$, the probability that a cell survives its whole
cycle when therapy kills it at constant rate $m$. For $\mu = g(\tau)\,d\tau$ it is the Laplace
transform $\widehat g(m) = \int_0^\infty e^{-m\tau} g(\tau)\,d\tau$ of the cycle-length density.
As a Bochner integral it is $0$ when $\tau \mapsto e^{-m\tau}$ is not $\mu$-integrable.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.2),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def cycleLaplace (μ : Measure ℝ) (m : ℝ) : ℝ :=
  ∫ τ, Real.exp (-(m * τ)) ∂μ

/-- **Mean offspring number of a tumour cell lineage.** For a cycle-length law $\mu$ and a death
rate $m$, the number $\langle a\rangle = 2\,\mathcal L\mu(m) = \int 2e^{-m\tau}\,d\mu(\tau)$: a
cell with cycle length $\tau$ leaves $2$ daughters with probability $e^{-m\tau}$ and none
otherwise, so it leaves $a(\tau) = 2e^{-m\tau}$ daughters on average.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eqs. (3.1) and (3.2),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def meanOffspring (μ : Measure ℝ) (m : ℝ) : ℝ :=
  2 * cycleLaplace μ m

/-- **Extinction threshold of the death rate.** For a cycle-length law $\mu$, the number
$m_* = \inf\{m \ge 0 : 2\,\mathcal L\mu(m) \le 1\}$. When $\mu$ is a probability law with
$\mu((-\infty, 0]) = 0$, it is the unique $m_* \ge 0$ with $2\,\mathcal L\mu(m_*) = 1$, and it is
positive (`meanOffspring_extinctionThreshold`, `extinctionThreshold_eq_iff`,
`extinctionThreshold_pos`). For other measures the infimum follows Lean's conventions
(`sInf ∅ = 0`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def extinctionThreshold (μ : Measure ℝ) : ℝ :=
  sInf {m : ℝ | 0 ≤ m ∧ meanOffspring μ m ≤ 1}

/-- **Offspring law of a tumour cell lineage.** For a cycle-length law $\mu$ and a death rate
$m$, the binary offspring law `binaryOffspring` with survival probability
$p = \mathcal L\mu(m)$: the measure $(1 - \mathcal L\mu(m))\,\delta_0 + \mathcal L\mu(m)\,\delta_2$
on $\mathbb N$ (coefficients through `ENNReal.ofReal`). A cell dies before dividing, leaving $0$
offspring, or survives its cycle and leaves $2$. For $m \ge 0$ and a probability law $\mu$ with
$\mu((-\infty, 0]) = 0$ it is a probability law (`isProbabilityMeasure_lineageOffspring`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 ($p_0 = 1 - e^{-m\tau}$,
$p_2 = e^{-m\tau}$, averaged over $\tau$ as in Eq. (3.2)), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def lineageOffspring (μ : Measure ℝ) (m : ℝ) : Measure ℕ :=
  binaryOffspring (cycleLaplace μ m)

section Shape

variable {μ : Measure ℝ}

private lemma ae_pos (hμ : μ (Iic 0) = 0) : ∀ᵐ τ ∂μ, 0 < τ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with τ hτ
  simpa using hτ

private lemma exp_le_one {m τ : ℝ} (hm : 0 ≤ m) (hτ : 0 < τ) : Real.exp (-(m * τ)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hm hτ.le))

private lemma aestronglyMeasurable_exp (m : ℝ) :
    AEStronglyMeasurable (fun τ : ℝ => Real.exp (-(m * τ))) μ :=
  (by fun_prop : Measurable fun τ : ℝ => Real.exp (-(m * τ))).aestronglyMeasurable

private lemma norm_exp_le (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    ∀ᵐ τ ∂μ, ‖Real.exp (-(m * τ))‖ ≤ 1 := by
  filter_upwards [ae_pos hμ] with τ hτ
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_le_one hm hτ

private lemma integrable_exp [IsFiniteMeasure μ] (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun τ => Real.exp (-(m * τ))) μ :=
  Integrable.of_bound (aestronglyMeasurable_exp m) 1 (norm_exp_le hμ hm)

variable [IsProbabilityMeasure μ]

private lemma measure_Ioi (hμ : μ (Iic 0) = 0) : μ (Ioi 0) = 1 :=
  (prob_compl_eq_zero_iff measurableSet_Ioi).1 (by rwa [compl_Ioi])

/-- **The Laplace transform of a cycle-length law at zero death rate.** For a probability law
$\mu$, $\mathcal L\mu(0) = 1$: without therapy every cell completes its cycle.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 ($\widehat g(0) = 1$ by
normalization), <https://arxiv.org/abs/2003.09342>. -/
theorem cycleLaplace_zero : cycleLaplace μ 0 = 1 := by
  simp [cycleLaplace]

/-- **The Laplace transform of a cycle-length law lies in the unit interval.** For a probability
law $\mu$ with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$,
$0 < \mathcal L\mu(m) \le 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.2),
<https://arxiv.org/abs/2003.09342>. -/
theorem cycleLaplace_mem_Ioc (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    cycleLaplace μ m ∈ Ioc 0 1 := by
  refine ⟨integral_exp_pos (integrable_exp hμ hm), ?_⟩
  calc cycleLaplace μ m ≤ ∫ _τ, (1 : ℝ) ∂μ :=
        integral_mono_ae (integrable_exp hμ hm) (integrable_const 1)
          (by filter_upwards [ae_pos hμ] with τ hτ using exp_le_one hm hτ)
    _ = 1 := by simp

/-- **Mean offspring number at zero death rate.** For a probability law $\mu$ of the cycle
length, $2\,\mathcal L\mu(0) = 2$: without therapy every cell leaves two daughters.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 ($\widehat g(0) = 1$,
Eq. (3.2)), <https://arxiv.org/abs/2003.09342>. -/
theorem meanOffspring_zero : meanOffspring μ 0 = 2 := by
  simp [meanOffspring, cycleLaplace_zero]

/-- **The mean offspring number decreases strictly with the death rate.** For a probability law
$\mu$ of the cycle length with $\mu((-\infty, 0]) = 0$, the map
$m \mapsto 2\int e^{-m\tau}\,d\mu(\tau)$ is strictly decreasing on $[0, \infty)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 (after Eq. (3.3)),
<https://arxiv.org/abs/2003.09342>. -/
theorem strictAntiOn_meanOffspring (hμ : μ (Iic 0) = 0) :
    StrictAntiOn (meanOffspring μ) (Ici 0) := by
  intro a ha b hb hab
  have hia := integrable_exp hμ (mem_Ici.1 ha)
  have hib := integrable_exp hμ (mem_Ici.1 hb)
  have hi : Integrable (fun τ => Real.exp (-(a * τ)) - Real.exp (-(b * τ))) μ := hia.sub hib
  have hpos : 0 < ∫ τ, (Real.exp (-(a * τ)) - Real.exp (-(b * τ))) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hi]
    · refine lt_of_lt_of_le (by rw [measure_Ioi hμ]; exact one_pos) (measure_mono ?_)
      intro τ (hτ : 0 < τ)
      rw [Function.mem_support, sub_ne_zero]
      exact (Real.exp_lt_exp.2 (by nlinarith)).ne'
    · filter_upwards [ae_pos hμ] with τ hτ
      exact sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
  rw [integral_sub hia hib] at hpos
  simp only [meanOffspring, cycleLaplace]
  linarith

/-- **The mean offspring number is continuous in the death rate.** For a probability law $\mu$ of
the cycle length with $\mu((-\infty, 0]) = 0$, the map $m \mapsto 2\int e^{-m\tau}\,d\mu(\tau)$
is continuous on $[0, \infty)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4) (the
solution $m_*$ of $\widehat g(m_*) = \frac12$), <https://arxiv.org/abs/2003.09342>. -/
theorem continuousOn_meanOffspring (hμ : μ (Iic 0) = 0) :
    ContinuousOn (meanOffspring μ) (Ici 0) := by
  have h : ContinuousOn (cycleLaplace μ) (Ici 0) :=
    continuousOn_of_dominated (bound := fun _ => 1)
      (fun m _ => aestronglyMeasurable_exp m) (fun _ hm => norm_exp_le hμ hm)
      (integrable_const 1) (ae_of_all _ fun τ => by fun_prop)
  exact continuousOn_const.mul h

/-- **The mean offspring number vanishes at infinite death rate.** For a probability law $\mu$ of
the cycle length with $\mu((-\infty, 0]) = 0$, $2\int e^{-m\tau}\,d\mu(\tau) \to 0$ as
$m \to \infty$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 (after Eq. (3.3)),
<https://arxiv.org/abs/2003.09342>. -/
theorem tendsto_meanOffspring_atTop (hμ : μ (Iic 0) = 0) :
    Tendsto (meanOffspring μ) atTop (𝓝 0) := by
  have h : Tendsto (cycleLaplace μ) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun m τ => Real.exp (-(m * τ))) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun m => aestronglyMeasurable_exp m)
      ((eventually_ge_atTop 0).mono fun m hm => norm_exp_le hμ hm) (integrable_const 1)
      (by
        filter_upwards [ae_pos hμ] with τ hτ
        exact Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hτ)))
    change Tendsto (fun m => ∫ τ, Real.exp (-(m * τ)) ∂μ) atTop (𝓝 0)
    simpa using this
  change Tendsto (fun m => 2 * cycleLaplace μ m) atTop (𝓝 0)
  simpa using h.const_mul 2

/-- **Existence and uniqueness of the extinction threshold.** For a probability law $\mu$ of the
cycle length with $\mu((-\infty, 0]) = 0$, there is exactly one death rate $m_* \ge 0$ with
$2\int e^{-m_*\tau}\,d\mu(\tau) = 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4),
<https://arxiv.org/abs/2003.09342>. -/
theorem existsUnique_meanOffspring_eq_one (hμ : μ (Iic 0) = 0) :
    ∃! m : ℝ, 0 ≤ m ∧ meanOffspring μ m = 1 := by
  obtain ⟨M, hM0, hM⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_order.1 (tendsto_meanOffspring_atTop hμ)).2 1 one_pos)).exists
  have hivt := intermediate_value_Icc' hM0
    ((continuousOn_meanOffspring hμ).mono Icc_subset_Ici_self)
  obtain ⟨m, hm, hm1⟩ := hivt ⟨hM.le, by rw [meanOffspring_zero]; norm_num⟩
  refine ⟨m, ⟨hm.1, hm1⟩, fun m' hm' => ?_⟩
  exact (strictAntiOn_meanOffspring hμ).injOn hm'.1 (mem_Ici.2 hm.1) (hm'.2.trans hm1.symm)

private lemma threshold_set_eq (hμ : μ (Iic 0) = 0) {m₀ : ℝ} (h0 : 0 ≤ m₀)
    (h1 : meanOffspring μ m₀ = 1) :
    {m : ℝ | 0 ≤ m ∧ meanOffspring μ m ≤ 1} = Ici m₀ := by
  ext m
  constructor
  · rintro ⟨hm, hle⟩
    exact ((strictAntiOn_meanOffspring hμ).le_iff_ge (mem_Ici.2 hm) (mem_Ici.2 h0)).1
      (hle.trans h1.ge)
  · intro hm
    refine ⟨h0.trans hm, ?_⟩
    rw [← h1]
    exact ((strictAntiOn_meanOffspring hμ).le_iff_ge (mem_Ici.2 (h0.trans hm))
      (mem_Ici.2 h0)).2 hm

/-- **Characterization of the extinction threshold.** For a probability law $\mu$ of the cycle
length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$, $m = m_*$ iff
$2\int e^{-m\tau}\,d\mu(\tau) = 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4),
<https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_eq_iff (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    extinctionThreshold μ = m ↔ meanOffspring μ m = 1 := by
  obtain ⟨m₀, ⟨h0, h1⟩, huniq⟩ := existsUnique_meanOffspring_eq_one hμ
  have hm₀ : extinctionThreshold μ = m₀ := by
    rw [extinctionThreshold, threshold_set_eq hμ h0 h1, csInf_Ici]
  rw [hm₀]
  exact ⟨fun h => h ▸ h1, fun h => (huniq m ⟨hm, h⟩).symm⟩

/-- **The extinction threshold solves the threshold equation.** For a probability law $\mu$ of the
cycle length with $\mu((-\infty, 0]) = 0$, the threshold $m_*$ satisfies $m_* \ge 0$ and
$2\int e^{-m_*\tau}\,d\mu(\tau) = 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4),
<https://arxiv.org/abs/2003.09342>. -/
theorem meanOffspring_extinctionThreshold (hμ : μ (Iic 0) = 0) :
    0 ≤ extinctionThreshold μ ∧ meanOffspring μ (extinctionThreshold μ) = 1 := by
  obtain ⟨m₀, ⟨h0, h1⟩, -⟩ := existsUnique_meanOffspring_eq_one hμ
  have hm₀ := (extinctionThreshold_eq_iff hμ h0).2 h1
  exact hm₀ ▸ ⟨h0, h1⟩

/-- **The extinction threshold is positive.** For a probability law $\mu$ of the cycle length with
$\mu((-\infty, 0]) = 0$, $m_* > 0$: some therapy is needed to make the lineages subcritical.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1 (Eq. (3.4) with
$\widehat g(0) = 1$), <https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_pos (hμ : μ (Iic 0) = 0) : 0 < extinctionThreshold μ := by
  obtain ⟨h0, h1⟩ := meanOffspring_extinctionThreshold hμ
  refine lt_of_le_of_ne h0 fun h => ?_
  rw [← h, meanOffspring_zero] at h1
  norm_num at h1

/-- **Subcritical regime: death rates above the threshold.** For a probability law $\mu$ of the
cycle length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$, $m > m_*$ iff the mean
offspring number satisfies $2\int e^{-m\tau}\,d\mu(\tau) < 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eqs. (3.3) and (3.4),
<https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_lt_iff (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    extinctionThreshold μ < m ↔ meanOffspring μ m < 1 := by
  obtain ⟨h0, h1⟩ := meanOffspring_extinctionThreshold hμ
  rw [← h1]
  exact ((strictAntiOn_meanOffspring hμ).lt_iff_gt (mem_Ici.2 hm) (mem_Ici.2 h0)).symm

/-- **Supercritical regime: death rates below the threshold.** For a probability law $\mu$ of the
cycle length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$, $m < m_*$ iff the mean
offspring number satisfies $2\int e^{-m\tau}\,d\mu(\tau) > 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 2.2 (supercritical
branching, $a > 1$) and Section 3.1, Eq. (3.4), <https://arxiv.org/abs/2003.09342>. -/
theorem lt_extinctionThreshold_iff (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    m < extinctionThreshold μ ↔ 1 < meanOffspring μ m := by
  obtain ⟨h0, h1⟩ := meanOffspring_extinctionThreshold hμ
  rw [← h1]
  exact ((strictAntiOn_meanOffspring hμ).lt_iff_gt (mem_Ici.2 h0) (mem_Ici.2 hm)).symm

/-- **Critical and subcritical regimes: death rates at or above the threshold.** For a
probability law $\mu$ of the cycle length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$,
$m \ge m_*$ iff $2\int e^{-m\tau}\,d\mu(\tau) \le 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eqs. (3.3) and (3.4),
<https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_le_iff (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    extinctionThreshold μ ≤ m ↔ meanOffspring μ m ≤ 1 := by
  rw [← not_lt, lt_extinctionThreshold_iff hμ hm, not_lt]

end Shape

/-! ### Closed forms -/

/-- **Gamma cycle lengths are almost surely positive.** For all real $k$ and $r$, the Gamma law
with shape $k$ and rate $r$ (Mathlib's `gammaMeasure k r`, the measure with density
`gammaPDF k r`, which vanishes on $(-\infty, 0)$) gives mass $0$ to $(-\infty, 0]$. In particular
exponential cycle lengths (`expMeasure r = gammaMeasure 1 r`) are almost surely positive.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.5),
<https://arxiv.org/abs/2003.09342>. -/
theorem gammaMeasure_Iic_zero (k r : ℝ) : gammaMeasure k r (Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← setLIntegral_congr (Iio_ae_eq_Iic (μ := volume))]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- **Laplace transform of a Gamma cycle-length law.** For shape $k > 0$, scale $\theta > 0$ and
a death rate $m \ge 0$, the cycle-length density
$g(\tau) = \tau^{k-1}e^{-\tau/\theta} / (\theta^k\Gamma(k))$ on $[0, \infty)$ (Mathlib's
`gammaMeasure k θ⁻¹`, rate $\theta^{-1}$) has $\widehat g(m) = (1 + m\theta)^{-k}$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eqs. (3.5) and (3.6),
<https://arxiv.org/abs/2003.09342>. -/
theorem cycleLaplace_gammaMeasure {k θ m : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hm : 0 ≤ m) :
    cycleLaplace (gammaMeasure k θ⁻¹) m = (1 + m * θ) ^ (-k) := by
  set r := θ⁻¹ with hr_def
  have hr : 0 < r := inv_pos.2 hθ
  have hrm : 0 < r + m := by linarith
  have hmeas : Measurable (gammaPDF k r) := (measurable_gammaPDFReal k r).ennreal_ofReal
  rw [cycleLaplace, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk hr _), smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx => by
      simp [gammaPDFReal, show ¬ 0 ≤ x from hx]),
    integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (g := fun x =>
      r ^ k / Real.Gamma k * (x ^ (k - 1) * Real.exp (-((r + m) * x)))) (fun x hx => by
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.1 hx)
      simp only [gammaPDFReal, hx0, ↓reduceIte]
      rw [show -((r + m) * x) = -(r * x) + -(m * x) by ring, Real.exp_add]
      ring),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hk hrm]
  have hG := (Real.Gamma_pos_of_pos hk).ne'
  have hfrac : r / (r + m) = (1 + m * θ)⁻¹ := by
    rw [hr_def]
    field_simp
  rw [mul_comm ((1 / (r + m)) ^ k), ← mul_assoc, div_mul_cancel₀ _ hG,
    ← Real.mul_rpow hr.le (by positivity),
    mul_one_div, hfrac, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-- **Extinction threshold for Gamma cycle lengths.** For shape $k > 0$ and scale $\theta > 0$,
the Gamma cycle-length law (Mathlib's `gammaMeasure k θ⁻¹`) has extinction threshold
$m_* = (2^{1/k} - 1)/\theta$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.7),
<https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_gammaMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    extinctionThreshold (gammaMeasure k θ⁻¹) = (2 ^ (1 / k) - 1) / θ := by
  have := isProbabilityMeasure_gammaMeasure hk (inv_pos.2 hθ)
  have h2 : (1 : ℝ) ≤ 2 ^ (1 / k) := Real.one_le_rpow (by norm_num) (by positivity)
  have hm : 0 ≤ (2 ^ (1 / k) - 1) / θ := div_nonneg (by linarith) hθ.le
  rw [extinctionThreshold_eq_iff (gammaMeasure_Iic_zero k θ⁻¹) hm, meanOffspring,
    cycleLaplace_gammaMeasure hk hθ hm]
  have h1 : 1 + (2 ^ (1 / k) - 1) / θ * θ = (2 : ℝ) ^ (1 / k) := by
    field_simp
    ring
  rw [h1, ← Real.rpow_mul (by norm_num), show 1 / k * -k = -1 by field_simp,
    Real.rpow_neg_one]
  norm_num

/-- **Extinction threshold for exponential cycle lengths.** For a rate $\lambda > 0$, the
exponential cycle-length density $g(\tau) = \lambda e^{-\lambda\tau}$ on $[0, \infty)$ has
$\widehat g(m) = \lambda/(\lambda + m)$ for $m \ge 0$ and extinction threshold $m_* = \lambda$:
the Gamma case $k = 1$, $\theta = 1/\lambda$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eqs. (3.5)–(3.7) with
$k = 1$, <https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_expMeasure {r : ℝ} (hr : 0 < r) :
    (∀ m, 0 ≤ m → cycleLaplace (expMeasure r) m = r / (r + m)) ∧
      extinctionThreshold (expMeasure r) = r := by
  have hθ : 0 < r⁻¹ := inv_pos.2 hr
  have he : expMeasure r = gammaMeasure 1 (r⁻¹)⁻¹ := by rw [inv_inv]; rfl
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [he, cycleLaplace_gammaMeasure one_pos hθ hm, Real.rpow_neg_one]
    field_simp
  · rw [he, extinctionThreshold_gammaMeasure one_pos hθ]
    norm_num

/-- **Extinction threshold for a deterministic cycle length.** For a cycle length equal to
$\tau > 0$ for every cell, $\mathcal L\delta_\tau(m) = e^{-m\tau}$, so a lineage has mean offspring
number $a(\tau) = 2e^{-m\tau}$, and the extinction threshold is $m_* = \log 2/\tau$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.1),
<https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_dirac {τ : ℝ} (hτ : 0 < τ) :
    (∀ m, cycleLaplace (Measure.dirac τ) m = Real.exp (-(m * τ))) ∧
      extinctionThreshold (Measure.dirac τ) = Real.log 2 / τ := by
  have hlap : ∀ m, cycleLaplace (Measure.dirac τ) m = Real.exp (-(m * τ)) := fun m => by
    simp [cycleLaplace]
  refine ⟨hlap, ?_⟩
  have hμ : Measure.dirac τ (Iic 0) = 0 := by
    simp [Measure.dirac_apply' _ measurableSet_Iic, not_le.2 hτ]
  have hm : 0 ≤ Real.log 2 / τ := div_nonneg (Real.log_nonneg (by norm_num)) hτ.le
  rw [extinctionThreshold_eq_iff hμ hm, meanOffspring, hlap, div_mul_cancel₀ _ hτ.ne',
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-! ### The lineage Galton–Watson process -/

section Lineage

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The lineage offspring law is a probability law.** For a probability law $\mu$ of the cycle
length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$, the offspring law
$(1 - \mathcal L\mu(m))\,\delta_0 + \mathcal L\mu(m)\,\delta_2$ has total mass $1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1,
<https://arxiv.org/abs/2003.09342>. -/
theorem isProbabilityMeasure_lineageOffspring (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    IsProbabilityMeasure (lineageOffspring μ m) :=
  binaryOffspring_isProbabilityMeasure (cycleLaplace_mem_Ioc hμ hm).1.le
    (cycleLaplace_mem_Ioc hμ hm).2

omit [IsProbabilityMeasure μ] in
/-- **Mean of the lineage offspring law.** For a cycle-length law $\mu$ and a death rate $m$, the
offspring law $(1 - \mathcal L\mu(m))\,\delta_0 + \mathcal L\mu(m)\,\delta_2$ has mean
$2\,\mathcal L\mu(m)$, the mean offspring number $\langle a\rangle$ (in `ℝ≥0∞`, as the
Galton–Watson mean): `mean_binaryOffspring` at $p = \mathcal L\mu(m)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 2.2, Eq. (2.2), and
Section 3.1, Eqs. (3.1) and (3.2), <https://arxiv.org/abs/2003.09342>. -/
theorem mean_lineageOffspring (m : ℝ) :
    mean (lineageOffspring μ m) = ENNReal.ofReal (meanOffspring μ m) :=
  mean_binaryOffspring

/-- **Lineage extinction is almost sure exactly from the threshold on.** For a probability law
$\mu$ of the cycle length with $\mu((-\infty, 0]) = 0$ and a death rate $m \ge 0$, the
Galton–Watson process with offspring law
$(1 - \mathcal L\mu(m))\,\delta_0 + \mathcal L\mu(m)\,\delta_2$ dies out with probability $1$
iff $m \ge m_*$. Its mean $2\,\mathcal L\mu(m)$ is below $1$ for $m > m_*$ (subcritical;
`extinctionThreshold_lt_iff`), equal to $1$ at $m = m_*$ (critical;
`meanOffspring_extinctionThreshold`), where extinction is still almost sure, and above $1$ for
$m < m_*$ (supercritical; `lt_extinctionThreshold_iff`), where the extinction probability is
less than $1$: it is the least fixed point in $[0, 1]$ of the generating function of the
offspring law (`isLeast_extinctionProb_binaryOffspring`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 2.2 and Section 3.1,
Eqs. (3.3) and (3.4), <https://arxiv.org/abs/2003.09342>; the Galton–Watson extinction
criterion, K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), ch. I, for the
binary law (`extinctionProb_binaryOffspring_eq_one_iff`). -/
theorem extinctionProb_lineageOffspring_eq_one_iff (hμ : μ (Iic 0) = 0) {m : ℝ} (hm : 0 ≤ m) :
    extinctionProb (lineageOffspring μ m) = 1 ↔ extinctionThreshold μ ≤ m := by
  rw [lineageOffspring, extinctionProb_binaryOffspring_eq_one_iff
    (cycleLaplace_mem_Ioc hμ hm).1.le (cycleLaplace_mem_Ioc hμ hm).2,
    extinctionThreshold_le_iff hμ hm, meanOffspring]
  constructor <;> intro h <;> linarith

end Lineage

end Domains.Biology.CancerGenomics.DriftDivisionThreshold
