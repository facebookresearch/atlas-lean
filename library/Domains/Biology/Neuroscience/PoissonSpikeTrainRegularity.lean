/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.ExponentialMoments
public import MathlibExt.Probability.Distributions.PoissonKernel
public import MathlibExt.Probability.Process.PoissonProcessInterarrival
public import MathlibExt.Probability.Renewal.Process

/-!
# Fano factor and interspike-interval regularity of Poisson and refractory spike trains

The spike count of an inhomogeneous Poisson spike train has Fano factor one, the interspike
intervals of a homogeneous Poisson spike train have coefficient of variation one, and an absolute
refractory period lowers the coefficient of variation of a renewal spike train with exponential
waiting times below one (`fano_eq_one_and_cv`).

## Implementation notes

The inhomogeneous Poisson process with intensity `r` is the deterministic time change
`t ↦ N (Λ t)` of a rate-one Poisson process `N`, so its count at time `T` is `N (Λ T)`. Its law
comes from the increments of `N` (`ProbabilityTheory.IsPoissonProcess.hasLaw_sub` and
`ProbabilityTheory.IsPoissonProcess.ae_zero`), and the interspike intervals of a homogeneous
Poisson process are its interarrival times
(`ProbabilityTheory.IsPoissonProcess.hasLaw_interarrival`). The moments come from
`ProbabilityTheory.integral_natCast_poissonMeasure`,
`ProbabilityTheory.variance_natCast_poissonMeasure`,
`ProbabilityTheory.HasLaw.integral_eq_inv_of_expMeasure` and
`ProbabilityTheory.HasLaw.variance_eq_of_expMeasure`.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.PoissonSpikeTrainRegularity

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Fano factor and interspike-interval regularity of Poisson and refractory spike trains.** Let
$(\Omega, P)$ be a probability space.

1. Let $T > 0$, let $r : [0, T] \to [0, \infty)$ be locally integrable with
$\Lambda(T) = \int_0^T r(u)\, du > 0$, and let $N$ be a rate-one Poisson process. The
inhomogeneous Poisson process with intensity $r$ is the time change $t \mapsto N_{\Lambda(t)}$ of
$N$, so its spike count at time $T$ is $N_{\Lambda(T)}$. This count has the Poisson law of mean
$\Lambda(T)$ and Fano factor
$\operatorname{Var}(N_{\Lambda(T)}) / \mathbb{E}[N_{\Lambda(T)}] = 1$.
2. For a homogeneous Poisson process of rate $r > 0$, each interspike interval $I_k$ has the
exponential law of rate $r$, with $\mathbb{E}[I_k] = 1/r$, $\operatorname{Var}(I_k) = 1/r^2$ and
coefficient of variation $\sqrt{\operatorname{Var}(I_k)} / \mathbb{E}[I_k] = 1$.
3. For a renewal spike train with constant hazard $r > 0$ after an absolute refractory period
$\tau > 0$, whose intervals are $I_k = \tau + E_k$ with $E_k$ exponential of rate $r$, the mean
interval is $\tau + 1/r$, the variance is $1/r^2$ and the coefficient of variation is
$\sqrt{\operatorname{Var}(I_k)} / \mathbb{E}[I_k] = (1/r)/(\tau + 1/r) = 1/(1 + r\tau) < 1$.

The hypotheses $T > 0$ and the integrability of $r$ are the page's; the proof does not use them,
since the count's law depends only on the value $\Lambda(T) > 0$.

Source: as stated on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`neural-coding/spike-train-point-processes/inhomogeneous-poisson-spike-train-fano-and-cv.md`,
which credits [P. Dayan and L. F. Abbott, *Theoretical Neuroscience*
(Ch. 1, §1.4)][dayan2001theoretical] (not read; unverified); and
[W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*
(Ch. 7, §7.2 (item 1) and §7.3)][gerstner2014neuronal] (not read; unverified). -/
theorem fano_eq_one_and_cv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (∀ (N : ℝ≥0 → Ω → ℕ) (r : ℝ → ℝ) (T : ℝ≥0), IsPoissonProcess N 1 P → ∀ (_hT : 0 < T)
      (h_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 ≤ r u) (_h_int : IntervalIntegrable r volume 0 T),
        let Λ : ℝ≥0 := ⟨∫ u in (0 : ℝ)..(T : ℝ), r u, intervalIntegral.integral_nonneg T.2 h_nonneg⟩
        0 < (Λ : ℝ) →
          HasLaw (N Λ) (poissonMeasure Λ) P ∧
            Var[fun ω ↦ (N Λ ω : ℝ); P] / P[fun ω ↦ (N Λ ω : ℝ)] = 1) ∧
    (∀ (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0), IsPoissonProcess N r P → 0 < r → ∀ k : ℕ,
      HasLaw (PoissonProcess.interarrival N k) (expMeasure r) P ∧
        P[PoissonProcess.interarrival N k] = 1 / (r : ℝ) ∧
        Var[PoissonProcess.interarrival N k; P] = 1 / (r : ℝ) ^ 2 ∧
        √(Var[PoissonProcess.interarrival N k; P]) / P[PoissonProcess.interarrival N k] = 1) ∧
    (∀ (p : RenewalProcess P) (τ r : ℝ) (E : ℕ → Ω → ℝ), 0 < τ → 0 < r →
      (∀ k, HasLaw (E k) (expMeasure r) P) → (∀ k ω, p.gap k ω = τ + E k ω) → ∀ k : ℕ,
        P[p.gap k] = τ + 1 / r ∧ Var[p.gap k; P] = 1 / r ^ 2 ∧
        √(Var[p.gap k; P]) / P[p.gap k] = (1 / r) / (τ + 1 / r) ∧
        (1 / r) / (τ + 1 / r) = 1 / (1 + r * τ) ∧ 1 / (1 + r * τ) < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N r T hN _hT h_nonneg _h_int Λ hΛ
    have hlaw : HasLaw (N Λ) (poissonMeasure Λ) P := by
      have h := hN.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ Λ)
      rw [one_mul, tsub_zero] at h
      refine h.congr ?_
      filter_upwards [hN.ae_zero] with ω hω
      rw [hω, Nat.sub_zero]
    refine ⟨hlaw, ?_⟩
    have hcast : (fun ω ↦ (N Λ ω : ℝ)) = (fun n : ℕ ↦ (n : ℝ)) ∘ N Λ := rfl
    have hmean : P[fun ω ↦ (N Λ ω : ℝ)] = (Λ : ℝ) := by
      rw [hcast, hlaw.integral_comp (by fun_prop), integral_natCast_poissonMeasure]
    have hvar : Var[fun ω ↦ (N Λ ω : ℝ); P] = (Λ : ℝ) := by
      rw [hcast, ← variance_map (by fun_prop) hlaw.aemeasurable, hlaw.map_eq,
        variance_natCast_poissonMeasure]
    rw [hmean, hvar]
    exact div_self (ne_of_gt hΛ)
  · intro N r hN hr k
    have hlaw := hN.hasLaw_interarrival hr k
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hmean := hlaw.integral_eq_inv_of_expMeasure hr'
    have hvar := hlaw.variance_eq_of_expMeasure hr'
    refine ⟨hlaw, by rw [hmean, one_div], by rw [hvar, one_div, inv_pow], ?_⟩
    rw [hvar, hmean, Real.sqrt_sq (inv_nonneg.2 hr'.le)]
    exact div_self (inv_ne_zero hr'.ne')
  · intro p τ r E hτ hr hE hgap k
    have hgk : p.gap k = fun ω ↦ τ + E k ω := funext (hgap k)
    have hint : Integrable (E k) P := (hE k).integrable_of_expMeasure hr
    have hmeanE := (hE k).integral_eq_inv_of_expMeasure hr
    have hvarE := (hE k).variance_eq_of_expMeasure hr
    have hmean : P[p.gap k] = τ + 1 / r := by
      rw [hgk, integral_add (integrable_const τ) hint, integral_const, hmeanE]
      simp
    have hvar : Var[p.gap k; P] = 1 / r ^ 2 := by
      rw [hgk, variance_const_add (hE k).aemeasurable.aestronglyMeasurable, hvarE, one_div,
        inv_pow]
    have hcv : (1 / r) / (τ + 1 / r) = 1 / (1 + r * τ) := by
      field_simp
      ring
    refine ⟨hmean, hvar, ?_, hcv, ?_⟩
    · rw [hvar, hmean, one_div, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 hr.le), one_div]
    · rw [div_lt_one (by positivity)]
      linarith [mul_pos hr hτ]

end Domains.Biology.Neuroscience.PoissonSpikeTrainRegularity
