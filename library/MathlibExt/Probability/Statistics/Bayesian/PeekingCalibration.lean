/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Calibration of the posterior chance under peeking

May an A/B test be checked after every observation and stopped as soon as the posterior chance that
B beats A is high enough? Time is discrete: for a probability space with a filtration
$(\mathcal{F}_t)_{t \in \mathbb{N}}$ indexed by the natural numbers, an event $E$ and a stopping
time $\tau$ with values in $\{0, \dots, n\}$, so that the checks are made at the times
$0, \dots, n$, the posterior chance of $E$ at time $t$ is the conditional expectation
$P_t = \mathbb{E}[\mathbf{1}_E \mid \mathcal{F}_t]$, and $P_\tau$ is its value at the stopping time.
For every real $c$, $\mathbb{P}(E \cap \{P_\tau \ge c\}) \ge c\, \mathbb{P}(P_\tau \ge c)$: when
$\mathbb{P}(P_\tau \ge c) > 0$, the event $E$ holds with conditional probability at least $c$ on the
runs stopped with $P_\tau \ge c$, whatever the stopping time bounded by $n$. Here the parameter is
random: $E$ is an event of the probability space, for example that the conversion rate of B exceeds
that of A when both rates are drawn from a prior.

* `integral_indicator_mul_eq`: for a probability space with a filtration indexed by the natural
  numbers, a measurable event $E$, a stopping time $\tau$ with natural values, $\tau \le n$, and a
  bounded measurable $g$, the mean of $\mathbf{1}_E\, g(P_\tau)$ equals the mean of
  $P_\tau\, g(P_\tau)$.
* `mul_measureReal_le_measureReal_inter`: under the same hypotheses on the filtration, $E$ and
  $\tau$, for every real $c$, $c\,\mathbb{P}(P_\tau \ge c) \le \mathbb{P}(E \cap \{P_\tau \ge c\})$.

**Reading.** For a filtration indexed by the natural numbers, an event $E$ and a stopping time with
natural values bounded by $n$, calibration holds on average over the randomness of the parameter,
which needs a prior; it does not say that for one fixed parameter the declared event is right with
probability at least $c$. In the test, with a prior $1/2$ on two parameters $a$ and $b$ and two coin
tosses with head probabilities $1/2$ and $3/4$, the rule that stops after a first head declares $b$
in $5/8$ of the runs and is right in $3/5$ of them, as the theorem says; but when the parameter is
$a$, it declares $b$ in half of the runs, against a quarter for the rule that looks only after two
tosses.

## References

* W. Edwards, H. Lindman and L. J. Savage, *Bayesian statistical inference for psychological
  research*, Psychological Review 70 (1963).
* J. N. Rouder, *Optional stopping: no problem for Bayesians*, Psychonomic Bulletin & Review 21
  (2014).
* A. Deng, J. Lu and S. Chen, *Continuous monitoring of A/B tests without pain: optional stopping in
  Bayesian testing*, IEEE International Conference on Data Science and Advanced Analytics (DSAA)
  2016.
-/

@[expose] public section

namespace MathlibExt.Probability.PeekingCalibration

open MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

section Proofs

-- integrating against a bounded `m'`-measurable weight replaces `f` by its conditional expectation
private lemma integral_mul_condExp {m' : MeasurableSpace Ω} (hm : m' ≤ m) {f h : Ω → ℝ}
    (hf : Integrable f μ) (hh : StronglyMeasurable[m'] h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    ∫ ω, h ω * f ω ∂μ = ∫ ω, h ω * μ[f | m'] ω ∂μ := by
  have h1 := condExp_stronglyMeasurable_mul_of_bound hm hh hf C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  calc ∫ ω, h ω * f ω ∂μ = ∫ ω, (μ[h * f | m']) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, h ω * μ[f | m'] ω ∂μ := integral_congr_ae h1

-- the event that a stopping time with natural values equals `k` is in `ℱ k`
private lemma measurableSet_eq_nat {ℱ : Filtration ℕ m} {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) (k : ℕ) :
    MeasurableSet[ℱ k] {ω | τ ω = k} := by
  have h := hτ.measurableSet_eq k
  simpa using h

-- a function of the stopped time is a sum over the values of the time
private lemma sum_indicator_eq {τ : Ω → ℕ} {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) (F : ℕ → Ω → ℝ)
    (ω : Ω) : ∑ k ∈ Finset.range (n + 1), {ω | τ ω = k}.indicator (F k) ω = F (τ ω) ω := by
  have h := congrFun (stoppedValue_eq (u := F) (τ := fun ω => (τ ω : WithTop ℕ)) (N := n)
    fun ω => by exact_mod_cast hτn ω) ω
  have h' : stoppedValue F (fun ω => (τ ω : WithTop ℕ)) ω = F (τ ω) ω := rfl
  rw [h'] at h
  simpa [Finset.sum_apply] using h.symm

end Proofs

/-- **For a probability space with a filtration $(\mathcal{F}_t)$ indexed by the natural numbers, a
measurable event $E$, a stopping time $\tau$ with natural values bounded by $n$ and a bounded
measurable $g$, the mean of $\mathbf{1}_E\, g(P_\tau)$ equals the mean of $P_\tau\, g(P_\tau)$,
where $P_t$ is the conditional expectation of $\mathbf{1}_E$ given $\mathcal{F}_t$.** Let $\mu$ be a
probability measure, $(\mathcal{F}_t)_{t \in \mathbb{N}}$ a filtration, $E$ a measurable event,
$\tau$ a stopping time with natural values and $\tau \le n$, $g : \mathbb{R} \to \mathbb{R}$
measurable with $|g| \le C$, and $P_t = \mathbb{E}[\mathbf{1}_E \mid \mathcal{F}_t]$. Then
$\int \mathbf{1}_E\, g(P_{\tau})\, d\mu = \int P_{\tau}\, g(P_{\tau})\, d\mu$, where
$P_\tau(\omega) = P_{\tau(\omega)}(\omega)$.

Source: that posterior probabilities are not affected by the rule for stopping is the stopping-rule
principle of W. Edwards, H. Lindman and L. J. Savage, *Bayesian statistical inference for
psychological research*, Psychological Review 70 (1963). Derived here: this identity for bounded
stopping times in discrete time, and its proof. -/
theorem integral_indicator_mul_eq (ℱ : Filtration ℕ m) {E : Set Ω} (hE : MeasurableSet E)
    {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ))) {n : ℕ}
    (hτn : ∀ ω, τ ω ≤ n) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) :
    ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω * g (μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω) ∂μ =
      ∫ ω, μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω *
        g (μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω) ∂μ := by
  set f : Ω → ℝ := E.indicator (fun _ => (1 : ℝ)) with hf_def
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hE
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  set h : ℕ → Ω → ℝ := fun k => {ω | τ ω = k}.indicator (fun ω => g (μ[f | ℱ k] ω)) with hh_def
  have hhm : ∀ k, StronglyMeasurable[ℱ k] (h k) := fun k =>
    ((hg.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable).indicator
      (measurableSet_eq_nat hτ k)
  have hhC : ∀ k ω, |h k ω| ≤ C := fun k ω => by
    simp only [hh_def, Set.indicator]
    split_ifs
    · exact hgC _
    · simpa using hC0
  -- a product with the weight of the stopped time is a sum over the values of the time
  have hsum : ∀ (F : ℕ → Ω → ℝ) ω,
      ∑ k ∈ Finset.range (n + 1), h k ω * F k ω = g (μ[f | ℱ (τ ω)] ω) * F (τ ω) ω := by
    intro F ω
    rw [← sum_indicator_eq hτn (fun k ω => g (μ[f | ℱ k] ω) * F k ω) ω]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hh_def]
    exact (Set.indicator_mul_left _ _ _).symm
  have hint : ∀ k (F : Ω → ℝ), Integrable F μ → Integrable (fun ω => h k ω * F ω) μ :=
    fun k F hF => hF.bdd_mul ((hhm k).mono (ℱ.le k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hhC k ω)
  calc ∫ ω, f ω * g (μ[f | ℱ (τ ω)] ω) ∂μ
      = ∫ ω, ∑ k ∈ Finset.range (n + 1), h k ω * f ω ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [hsum (fun _ => f) ω, mul_comm]
    _ = ∑ k ∈ Finset.range (n + 1), ∫ ω, h k ω * f ω ∂μ :=
        integral_finsetSum _ fun k _ => hint k f hfi
    _ = ∑ k ∈ Finset.range (n + 1), ∫ ω, h k ω * μ[f | ℱ k] ω ∂μ :=
        Finset.sum_congr rfl fun k _ => integral_mul_condExp (ℱ.le k) hfi (hhm k) (hhC k)
    _ = ∫ ω, ∑ k ∈ Finset.range (n + 1), h k ω * μ[f | ℱ k] ω ∂μ :=
        (integral_finsetSum _ fun k _ => hint k _ integrable_condExp).symm
    _ = ∫ ω, μ[f | ℱ (τ ω)] ω * g (μ[f | ℱ (τ ω)] ω) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [hsum (fun k => μ[f | ℱ k]) ω, mul_comm]

/-- **For a probability space with a filtration $(\mathcal{F}_t)$ indexed by the natural numbers, a
measurable event $E$, a stopping time $\tau$ with natural values bounded by $n$ and every real $c$,
$c\,\mathbb{P}(P_\tau \ge c) \le \mathbb{P}(E \cap \{P_\tau \ge c\})$, where $P_t$ is the
conditional expectation of $\mathbf{1}_E$ given $\mathcal{F}_t$.** Let $\mu$ be a probability
measure, $(\mathcal{F}_t)_{t \in \mathbb{N}}$ a filtration, $E$ a measurable event, $\tau$ a
stopping time with natural values and $\tau \le n$,
$P_t = \mathbb{E}[\mathbf{1}_E \mid \mathcal{F}_t]$ and $c$ a real number. Then
$c\, \mu(P_\tau \ge c) \le \mu(E \cap \{P_\tau \ge c\})$.

Source: calibration of the posterior under optional stopping is shown by simulation in J. N. Rouder,
*Optional stopping: no problem for Bayesians*, Psychonomic Bulletin & Review 21 (2014), and in the
setting of A/B tests in A. Deng, J. Lu and S. Chen, *Continuous monitoring of A/B tests without
pain: optional stopping in Bayesian testing*, IEEE International Conference on Data Science and
Advanced Analytics (DSAA) 2016. Derived here: this inequality for bounded stopping times
in discrete time, and its proof. -/
theorem mul_measureReal_le_measureReal_inter (ℱ : Filtration ℕ m) {E : Set Ω}
    (hE : MeasurableSet E) {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ)))
    {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) (c : ℝ) :
    c * μ.real {ω | c ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω} ≤
      μ.real (E ∩ {ω | c ≤ μ[E.indicator (fun _ => (1 : ℝ)) | ℱ (τ ω)] ω}) := by
  set f : Ω → ℝ := E.indicator (fun _ => (1 : ℝ)) with hf_def
  set Q : Ω → ℝ := fun ω => μ[f | ℱ (τ ω)] ω with hQ_def
  have hQ : Q = fun ω => ∑ k ∈ Finset.range (n + 1), {ω | τ ω = k}.indicator (μ[f | ℱ k]) ω :=
    funext fun ω => (sum_indicator_eq hτn (fun k => μ[f | ℱ k]) ω).symm
  have hQm : Measurable Q := by
    rw [hQ]
    exact Finset.measurable_sum _ fun k _ =>
      (stronglyMeasurable_condExp.mono (ℱ.le k)).measurable.indicator
        (ℱ.le k _ (measurableSet_eq_nat hτ k))
  have hQi : Integrable Q μ := by
    rw [hQ]
    exact integrable_finsetSum _ fun k _ =>
      integrable_condExp.indicator (ℱ.le k _ (measurableSet_eq_nat hτ k))
  set S : Set Ω := {ω | c ≤ Q ω} with hS_def
  have hS : MeasurableSet S := measurableSet_le measurable_const hQm
  have ha := integral_indicator_mul_eq (μ := μ) ℱ hE hτ hτn (g := (Set.Ici c).indicator 1)
    (measurable_one.indicator measurableSet_Ici) (C := 1) fun x => by
      by_cases hx : x ∈ Set.Ici c <;> simp [hx]
  have hl : ∫ ω, f ω * (Set.Ici c).indicator 1 (Q ω) ∂μ = μ.real (E ∩ S) := by
    rw [← integral_indicator_one (hE.inter hS)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h1 : ω ∈ E <;> by_cases h2 : c ≤ Q ω <;> simp [hf_def, hS_def, h1, h2, Set.indicator]
  have hr : c * μ.real S ≤ ∫ ω, Q ω * (Set.Ici c).indicator 1 (Q ω) ∂μ := by
    rw [← integral_indicator_one hS, ← integral_const_mul]
    refine integral_mono (((integrable_const (1 : ℝ)).indicator hS).const_mul c)
      (hQi.mul_bdd (c := 1) ?_ ?_) fun ω => ?_
    · exact ((measurable_one.indicator measurableSet_Ici).comp hQm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      by_cases h : c ≤ Q ω <;> simp [Set.indicator, h]
    · by_cases h : c ≤ Q ω <;> simp [hS_def, Set.indicator, h]
  have hl' : ∫ ω, f ω * (Set.Ici c).indicator 1 (Q ω) ∂μ =
      ∫ ω, Q ω * (Set.Ici c).indicator 1 (Q ω) ∂μ := ha
  linarith [hl, hr, hl']

end MathlibExt.Probability.PeekingCalibration
