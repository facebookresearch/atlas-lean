/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CompetingExponentialClocks

import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Reliability.FiniteSystemReliability

/-!
# Copies of a task run at the same time

An agent can start one attempt at a task, or $k$ copies of it at the same time; all copies run until
the first one ends and are then stopped at no cost. The first completion is no later than any
individual completion. Does it cost more work? Let $T \ge 0$ be the integrable time of one attempt,
with survival function $S(t)=P(T>t)$. Let $M_k$ be the first end of $k\ge 1$ independent copies with
the law of $T$; their total work is $k M_k$. Then $P(M_k > t) = S(t)^k$, and the answer depends on
the shape of $S$. The law of $T$ is *new worse than used* when $S(s + t) \ge S(s)\, S(t)$ for all
$s, t \ge 0$: an attempt that has run for a time $s$ without ending is no closer to its end than a
new one. It is *new better than used* when $S(s + t) \le S(s)\, S(t)$ for all $s, t \ge 0$. The mean
work $k\,E\,M_k$ is at most $E\,T$ for a new worse than used law and at least $E\,T$ for a new
better than used law. For an exponential law of positive rate the mean time is $E\,T/k$ for
unchanged mean work; for a constant time the copies use $k$ times the work and save no time. The
last theorem is about attempts that are right or wrong, made $k$ at a time until a round has a right
one.

* `firstEnd`: the time $\min_i T_i$ at which the first of $k$ copies ends.
* `attemptsInRounds`: the number of attempts made in rounds of $k$ until a round has a right
  attempt.
* `first_copy_to_end`: for $k \ge 1$ independent copies, $P(M_k > t) = S(t)^k$; for nonnegative
  integrable times, $E\,M_k = \int_0^\infty S(t)^k\, dt \le E\,T$.
* `copies_and_work`: for $k \ge 1$ independent copies of nonnegative integrable times,
  $k\, E\,M_k \le E\,T$ if the law is new worse than used, and $k\, E\,M_k \ge E\,T$ if it is new
  better than used.
* `exponential_copies`: for $k \ge 1$ independent exponential copies of rate $r > 0$, $M_k$ is
  exponential of rate $k r$ and $k\, E\,M_k = E\,T = 1/r$.
* `constant_copies`: for $k \ge 1$ copies of the constant time $\tau$, $E\,M_k = \tau$ and
  $k\, E\,M_k = k\, E\,T$.
* `rounds_of_attempts`: for independent attempts each right with probability $p > 0$, rounds of
  $k \ge 1$ attempts use on average $k/(1 - (1 - p)^k)$ attempts, between $1/p$ and $1/p + k - 1$.

**Reading.** For independent copies of a nonnegative integrable time, when an attempt that has run
for a while without ending is no closer to its end than a new one, several copies at the same time
cost on average no more work than one attempt. For a new better than used law, mean work lies
between $E\,T$ and $k\,E\,T$. The new worse than used condition is not necessary for two copies to
save mean work: for times $1$ and $1000$ of probabilities $9/10$ and $1/10$, $S(1)=1/10<S(1/2)^2=1$,
yet $2\,E\,M_2=21.98$ and $E\,T=100.9$ (a test). The last theorem is meant for independent attempts,
each right with probability $p > 0$, made in synchronized rounds by $k \ge 1$ copies until the first
successful round. Not claimed: attempts that depend on each other or share work, the cost of
starting or stopping an attempt, or the best number of copies when time and work have prices.

## References

* NIST/SEMATECH *e-Handbook of Statistical Methods*, National Institute of Standards and Technology,
  2012, §§8.1.8.2–3 (not read; unverified).
* R. E. Barlow and F. Proschan, *Statistical Theory of Reliability and Life Testing: Probability
  Models*, Holt, Rinehart and Winston, 1975 (not read; unverified).
* W. Weibull, *A statistical distribution function of wide applicability*, Journal of Applied
  Mechanics 18 (1951), 293–297 (not read; unverified).
* K. Sigman, *Continuous-Time Markov Chains*, lecture notes, Columbia University, §1.5 (not read;
  unverified).
* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and
  signal peptide prediction using dynamic Bayesian networks*, PLoS Computational Biology 4(11)
  (2008), e1000213 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.ParallelCopies

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The time at which the first of $k$ copies ends.** For $k \ge 1$ and real numbers
$T_1(\omega), \dots, T_k(\omega)$, the times that $k$ copies of a task need for the outcome
$\omega$, the first end is $\min_i T_i(\omega)$.

Source: the time to the first component failure is the lifetime of a series system: NIST/SEMATECH
*e-Handbook of Statistical Methods*, National Institute of Standards and Technology, 2012,
§§8.1.8.2–3 (not read; unverified); written here for arbitrary real times. -/
noncomputable def firstEnd {k : ℕ} [NeZero k] (T : Fin k → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => T i ω

/-- **The number of attempts made in rounds of $k$ until a round has a right attempt.** Let $k$ be a
natural number and $W_0, W_1, \dots$ attempts, each right ($W_j = $ true) or wrong ($W_j = $ false).
Round $n = 0, 1, \dots$ consists of the attempts $nk, \dots, nk + k - 1$ and is made when all the
attempts of the $n$ earlier rounds are wrong. The number of attempts is $\sum_{n \ge 0} k\, \mathbf
1\{W_j = \text{false for all } j < nk\}$, in $[0, \infty]$: for $k \ge 1$ it is infinite when no
attempt is ever right, and it is $0$ for $k = 0$.

Source: The count is constant-cost retry work with cost $k$ per round. Introduced here as notation
for this count on a sequence of individual attempts. -/
noncomputable def attemptsInRounds (k : ℕ) (W : ℕ → Ω → Bool) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, Set.indicator {ω | ∀ j < n * k, W j ω = false} (fun _ => (k : ℝ≥0∞)) ω

-- The first end is a measurable function of measurable copies.
private theorem measurable_firstEnd {k : ℕ} [NeZero k] {T : Fin k → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) : Measurable (firstEnd T) := by
  apply measurable_of_Ioi
  intro t
  have h : firstEnd T ⁻¹' Ioi t = ⋂ i : Fin k, T i ⁻¹' Ioi t := by
    ext ω
    simp [firstEnd, Finset.lt_inf'_iff]
  rw [h]
  exact MeasurableSet.iInter fun i => hT i measurableSet_Ioi

-- A copy with law `ν` survives past `t` with the probability `ν (t, ∞)`.
private theorem measureReal_lt_of_hasLaw {P : Measure Ω} {ν : Measure ℝ} {X : Ω → ℝ}
    (hX : Measurable X) (h : HasLaw X ν P) (t : ℝ) :
    P.real {ω | t < X ω} = ν.real (Ioi t) := by
  rw [← h.map_eq, map_measureReal_apply hX measurableSet_Ioi]
  rfl

-- The survival function of a law on the real line is antitone, hence measurable.
private theorem measurable_survival (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable fun t => ν.real (Ioi t) :=
  Antitone.measurable fun _ _ hst => measureReal_mono (Ioi_subset_Ioi hst)

-- The survival function of an integrable law on `[0, ∞)` is integrable on `(0, ∞)`, and its
-- integral there is the mean.
private theorem survival_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable (fun x => x) ν) :
    IntegrableOn (fun t => ν.real (Ioi t)) (Ioi 0) ∧
      ∫ x, x ∂ν = ∫ t in Ioi 0, ν.real (Ioi t) := by
  have hm := (Reliability.mean_lifetime_eq_survival_integral ν measurable_id hν).2.mpr hint
  refine ⟨⟨(measurable_survival ν).aestronglyMeasurable, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    have he : ∀ t, ‖ν.real (Ioi t)‖ₑ = ν {ω | t < id ω} := fun t => by
      rw [Real.eNorm_eq_ofReal measureReal_nonneg, ofReal_measureReal]
      rfl
    simp_rw [he]
    exact hm
  · exact hint.integral_eq_integral_meas_lt hν

/-- **The first of $k \ge 1$ independent copies with the law $\nu$ ends later than $t$ with
probability $S(t)^k$, where $S(t) = \nu((t, \infty))$; for nonnegative integrable times its mean is
$\int_0^\infty S(t)^k\, dt$, at most the mean time $E\,T$ of one attempt.** Let $k \ge 1$ and let
$\nu$ be a law on the real line, the law of the time $T$ that one attempt at a task needs (a time or
a number of tokens), with survival function $S(t) = \nu((t, \infty)) = P(T > t)$. Let
$T_1, \dots, T_k$ be independent measurable random variables, each with the law $\nu$: $k$ copies of
the task, started at the same time. Independence makes the underlying measure a probability measure.
Let $M_k = \min_i T_i$ be the time at which the first copy ends. All copies run until then and are
stopped at no cost, so that together they use the work $k M_k$.

1. $P(M_k > t) = S(t)^k$ for every real $t$.
2. If $T \ge 0$ almost surely and $E\,T$ is finite, then $M_k$ is integrable,
   $E\,M_k = \int_{(0, \infty)} S(t)^k\, dt$ and $E\,M_k \le E\,T$.

By item 2 the $k$ copies use on average the work $k\, E\,M_k \le k\, E\,T$.

Source: for nonnegative lifetimes and $t \ge 0$, item 1 is the series-system formula: NIST/SEMATECH
*e-Handbook of Statistical Methods*, National Institute of Standards and Technology, 2012,
§§8.1.8.2–3 (not read; unverified). The product of independent survival probabilities is the
weakest-link formula of W. Weibull, *A statistical distribution function of wide applicability*,
Journal of Applied Mechanics 18 (1951), 293–297 (not read; unverified). Derived here: the mean
comparison in item 2, with its proof. -/
theorem first_copy_to_end {k : ℕ} [NeZero k] {P : Measure Ω} {ν : Measure ℝ}
    {T : Fin k → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (hlaw : ∀ i, HasLaw (T i) ν P)
    (hind : iIndepFun T P) :
    (∀ t, P.real {ω | t < firstEnd T ω} = ν.real (Ioi t) ^ k) ∧
    ((∀ᵐ x ∂ν, 0 ≤ x) → Integrable (fun x => x) ν →
      Integrable (firstEnd T) P ∧
      ∫ ω, firstEnd T ω ∂P = ∫ t in Ioi 0, ν.real (Ioi t) ^ k ∧
      ∫ ω, firstEnd T ω ∂P ≤ ∫ x, x ∂ν) := by
  have hsurv : ∀ t, P.real {ω | t < firstEnd T ω} = ν.real (Ioi t) ^ k := by
    intro t
    have hset : {ω | t < firstEnd T ω} = ⋂ i ∈ (Finset.univ : Finset (Fin k)), T i ⁻¹' Ioi t := by
      ext ω
      simp [firstEnd, Finset.lt_inf'_iff]
    rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul Finset.univ
      (fun _ _ => measurableSet_Ioi), ENNReal.toReal_prod]
    have h1 : ∀ i, (P (T i ⁻¹' Ioi t)).toReal = ν.real (Ioi t) := fun i =>
      measureReal_lt_of_hasLaw (hT i) (hlaw i) t
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hsurv, fun hν hint => ?_⟩
  have hpos : ∀ i, ∀ᵐ ω ∂P, 0 ≤ T i ω := fun i =>
    ae_of_ae_map (hlaw i).aemeasurable (p := fun x => 0 ≤ x) (by rw [(hlaw i).map_eq]; exact hν)
  have hpos' : ∀ᵐ ω ∂P, 0 ≤ firstEnd T ω := by
    filter_upwards [ae_all_iff.2 hpos] with ω hω
    exact Finset.le_inf' _ _ fun i _ => hω i
  have hT0 : Integrable (T 0) P := by
    have h := (integrable_map_measure (f := T 0) (g := fun x : ℝ => x)
      (by rw [(hlaw 0).map_eq]; exact hint.aestronglyMeasurable) (hT 0).aemeasurable).mp
      (by rw [(hlaw 0).map_eq]; exact hint)
    exact h
  have hle : ∀ ω, firstEnd T ω ≤ T 0 ω := fun ω => Finset.inf'_le _ (Finset.mem_univ 0)
  have hint' : Integrable (firstEnd T) P := by
    refine hT0.mono' (measurable_firstEnd hT).aestronglyMeasurable ?_
    filter_upwards [hpos'] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
    exact hle ω
  refine ⟨hint', ?_, ?_⟩
  · rw [hint'.integral_eq_integral_meas_lt hpos']
    simp only [hsurv]
  · calc ∫ ω, firstEnd T ω ∂P ≤ ∫ ω, T 0 ω ∂P := integral_mono hint' hT0 hle
      _ = ∫ x, x ∂ν := (hlaw 0).integral_eq

/-- **For $k \ge 1$ independent copies of nonnegative integrable times with the law $\nu$, survival
function $S(t) = \nu((t, \infty))$ and first end $M_k$: if the law is new worse than used,
$S(s + t) \ge S(s)\, S(t)$ for all $s, t \ge 0$, the copies use on average at most the work of one
attempt, $k\, E\,M_k \le E\,T$; if it is new better than used, $S(s + t) \le S(s)\, S(t)$ for all
$s, t \ge 0$, they use at least that work, $k\, E\,M_k \ge E\,T$.** Let $k \ge 1$ and let $\nu$ be a
law on the real line, the law of the time $T$ that one attempt at a task needs (a time or a number
of tokens), with survival function $S(t) = \nu((t, \infty)) = P(T > t)$. Let $T_1, \dots, T_k$ be
independent measurable random variables, each with the law $\nu$: $k$ copies of the task, started at
the same time. Independence makes the underlying measure a probability measure. Let
$M_k = \min_i T_i$ be the time at which the first copy ends. All copies run until then and are
stopped at no cost, so that together they use the work $k M_k$. Assume $T \ge 0$ almost surely and
$E\,T$ finite. The law is *new worse than used* when $S(s + t) \ge S(s)\, S(t)$ for all
$s, t \ge 0$: for $S(s) > 0$ this says $P(T > s + t \mid T > s) \ge P(T > t)$, an attempt that has
run for a time $s$ without ending is no closer to its end than a new one. It is *new better than
used* when $S(s + t) \le S(s)\, S(t)$ for all $s, t \ge 0$. The names come from reliability, where
$T$ is a lifetime.

1. If the law is new worse than used, then $k\, E\,M_k \le E\,T$.
2. If the law is new better than used, then $k\, E\,M_k \ge E\,T$.

Under the first condition the result also comes at least $k$ times as fast on average: $E\,M_k \le
E\,T / k$. When both conditions hold, $k\, E\,M_k = E\,T$. No claim is made that one of the two
conditions holds for a given law.

Source: the classes of new better than used and new worse than used laws are studied in R. E. Barlow
and F. Proschan, *Statistical Theory of Reliability and Life Testing: Probability Models*, Holt,
Rinehart and Winston, 1975 (not read; unverified). Derived here: items 1 and 2 and their proofs. -/
theorem copies_and_work {k : ℕ} [NeZero k] {P : Measure Ω} {ν : Measure ℝ}
    {T : Fin k → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (hlaw : ∀ i, HasLaw (T i) ν P)
    (hind : iIndepFun T P) (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable (fun x => x) ν) :
    ((∀ s t, 0 ≤ s → 0 ≤ t → ν.real (Ioi s) * ν.real (Ioi t) ≤ ν.real (Ioi (s + t))) →
      k * ∫ ω, firstEnd T ω ∂P ≤ ∫ x, x ∂ν) ∧
    ((∀ s t, 0 ≤ s → 0 ≤ t → ν.real (Ioi (s + t)) ≤ ν.real (Ioi s) * ν.real (Ioi t)) →
      ∫ x, x ∂ν ≤ k * ∫ ω, firstEnd T ω ∂P) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 ‹_›
  set S : ℝ → ℝ := fun t => ν.real (Ioi t) with hS
  obtain ⟨hSi, hET⟩ := survival_integral hν hint
  have hEM := ((first_copy_to_end hT hlaw hind).2 hν hint).2.1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hS0 : ∀ t, 0 ≤ S t := fun t => measureReal_nonneg
  have hS1 : ∀ t, S t ≤ 1 := fun t => measureReal_le_one
  have hSk : IntegrableOn (fun t => S t ^ k) (Ioi 0) := by
    refine hSi.mono' ((measurable_survival ν).pow_const k).aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hS0 t) k)]
    exact pow_le_of_le_one (hS0 t) (hS1 t) (NeZero.ne k)
  have hSkt : IntegrableOn (fun t => S (k * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff S 0 hk0).2 (by simpa using hSi)
  have hchange : (k : ℝ) * ∫ t in Ioi 0, S (k * t) = ∫ t in Ioi 0, S t := by
    rw [integral_comp_mul_left_Ioi S 0 hk0, mul_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hk0.ne', one_mul]
  constructor
  · intro hsup
    have hpow : ∀ t, 0 ≤ t → ∀ n : ℕ, 1 ≤ n → S t ^ n ≤ S (n * t) := by
      intro t ht n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        calc S t ^ (n + 1) = S t ^ n * S t := pow_succ _ _
          _ ≤ S (n * t) * S t := mul_le_mul_of_nonneg_right ih (hS0 t)
          _ ≤ S (n * t + t) := hsup _ _ (by positivity) ht
          _ = S ((n + 1 : ℕ) * t) := by push_cast; ring_nf
    rw [hEM, hET, ← hchange]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    exact setIntegral_mono_on hSk hSkt measurableSet_Ioi fun t ht =>
      hpow t (le_of_lt ht) k (Nat.one_le_iff_ne_zero.2 (NeZero.ne k))
  · intro hsub
    have hpow : ∀ t, 0 ≤ t → ∀ n : ℕ, 1 ≤ n → S (n * t) ≤ S t ^ n := by
      intro t ht n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        calc S ((n + 1 : ℕ) * t) = S (n * t + t) := by push_cast; ring_nf
          _ ≤ S (n * t) * S t := hsub _ _ (by positivity) ht
          _ ≤ S t ^ n * S t := mul_le_mul_of_nonneg_right ih (hS0 t)
          _ = S t ^ (n + 1) := (pow_succ _ _).symm
    rw [hEM, hET, ← hchange]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    exact setIntegral_mono_on hSkt hSk measurableSet_Ioi fun t ht =>
      hpow t (le_of_lt ht) k (Nat.one_le_iff_ne_zero.2 (NeZero.ne k))

/-- **For $k \ge 1$ independent copies with the exponential law of rate $r > 0$, the first end has
the exponential law of rate $k r$, its mean is $1/(k r)$, and the copies use on average the work
$k\, E\,M_k = 1/r$, the mean $E\,T$ of one attempt.** Let $r > 0$, $k \ge 1$ and let
$T_1, \dots, T_k$ be independent measurable random variables, each with the exponential law of rate
$r$, of mean $E\,T = 1/r$; let $M_k = \min_i T_i$.

1. $M_k$ has the exponential law of rate $k r$.
2. $E\,M_k = 1/(k r)$.
3. $k\, E\,M_k = E\,T$.
4. $E\,T = 1/r$.

Thus the mean time is divided by $k$ and mean work is unchanged.

Source: item 1 is the equal-rate case of competing exponential clocks, and items 2 and 4 use the
mean of an exponential holding time, the reciprocal of its rate: K. Sigman, *Continuous-Time Markov
Chains*, lecture notes, Columbia University, §1.5 (not read; unverified), for the two-clock birth
and death setting. Derived here: the work identity in item 3, with its proof. -/
theorem exponential_copies {k : ℕ} [NeZero k] {P : Measure Ω} {r : ℝ} (hr : 0 < r)
    {T : Fin k → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    (hlaw : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) :
    HasLaw (firstEnd T) (expMeasure (k * r)) P ∧
    ∫ ω, firstEnd T ω ∂P = (k * r)⁻¹ ∧
    k * ∫ ω, firstEnd T ω ∂P = ∫ x, x ∂(expMeasure r) ∧
    ∫ x, x ∂(expMeasure r) = r⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos
    (Nat.pos_of_ne_zero (NeZero.ne k))).symm⟩
  obtain ⟨J, -, -, hTlaw, -⟩ :=
    competing_exponential_clocks (fun _ => r) (fun _ => hr) hT hlaw hind
  have hsum : (∑ _i : Fin (n + 1), r) = ((n + 1 : ℕ) : ℝ) * r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hTlaw
  have hlaw' : HasLaw (firstEnd T) (expMeasure (((n + 1 : ℕ) : ℝ) * r)) P := hTlaw
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) * r := by positivity
  have hmean := hlaw'.integral_eq_inv_of_expMeasure hpos
  refine ⟨hlaw', hmean, ?_, integral_id_expMeasure hr⟩
  rw [hmean, integral_id_expMeasure hr]
  field_simp

/-- **For $k\ge 1$ copies each taking time $\tau$ almost surely, the mean first completion time is
$\tau$ and mean total work is $k\tau$.** Let $k \ge 1$, $\tau$ a real number and $T_1, \dots, T_k$
random variables on a probability space, each equal to $\tau$ almost surely (each with the law of
the point mass at $\tau$); no independence is needed. Let $M_k = \min_i T_i$.

1. $E\,M_k = \tau$.
2. $k\, E\,M_k = k\, E\,T$, where $E\,T = \tau$ is the mean of one attempt.

For $\tau \ge 0$ the work $k\, E\,M_k = k \tau$ equals $k\, E\,T$, the largest value that the bound
$E\,M_k \le E\,T$ allows for independent copies of a nonnegative integrable time.

Source: derived here. -/
theorem constant_copies {k : ℕ} [NeZero k] {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ}
    {T : Fin k → Ω → ℝ} (hlaw : ∀ i, HasLaw (T i) (Measure.dirac τ) P) :
    ∫ ω, firstEnd T ω ∂P = τ ∧
    k * ∫ ω, firstEnd T ω ∂P = k * ∫ x, x ∂(Measure.dirac τ) := by
  have hc : ∀ i, ∀ᵐ ω ∂P, T i ω = τ := fun i =>
    ae_of_ae_map (hlaw i).aemeasurable (p := fun x => x = τ)
      (by rw [(hlaw i).map_eq]; exact (ae_dirac_iff (measurableSet_singleton τ)).2 rfl)
  have he : ∀ᵐ ω ∂P, firstEnd T ω = τ := by
    filter_upwards [ae_all_iff.2 hc] with ω hω
    simp only [firstEnd, hω, Finset.inf'_const]
  have hint : ∫ ω, firstEnd T ω ∂P = τ := by
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  refine ⟨hint, ?_⟩
  rw [hint, integral_dirac]

-- The two bounds on the mean number of attempts in rounds of `k`.
private theorem attempts_bounds {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - (1 - p) ^ k ∧ 1 / p ≤ k / (1 - (1 - p) ^ k) ∧
      k / (1 - (1 - p) ^ k) ≤ 1 / p + (k - 1) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hlt : (1 - p) ^ k < 1 := pow_lt_one₀ hq0 (by linarith) (by omega)
  have hpos : 0 < 1 - (1 - p) ^ k := by linarith
  refine ⟨hpos, ?_, ?_⟩
  · -- Bernoulli's inequality: `1 - (1 - p) ^ k ≤ k p`.
    have hb := one_add_mul_le_pow (a := -p) (by linarith) k
    have hb' : 1 - k * p ≤ (1 - p) ^ k := by
      rw [show (1 : ℝ) - p = 1 + -p by ring]
      linarith
    rw [div_le_div_iff₀ hp hpos]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hb := one_add_mul_le_pow (a := p) (by linarith) m
    have hsq : (1 + p) ^ m * (1 - p) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hmain : (1 + m * p) * (1 - p) ^ (m + 1) ≤ 1 - p := by
      have h1 : (1 + m * p) * (1 - p) ^ m ≤ (1 + p) ^ m * (1 - p) ^ m :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg hq0 m)
      calc (1 + m * p) * (1 - p) ^ (m + 1) = (1 + m * p) * (1 - p) ^ m * (1 - p) := by ring
        _ ≤ 1 * (1 - p) := mul_le_mul_of_nonneg_right (h1.trans hsq) hq0
        _ = 1 - p := one_mul _
    rw [div_le_iff₀ hpos]
    push_cast
    have : 1 / p + ((m : ℝ) + 1 - 1) = (1 + m * p) / p := by field_simp; ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith

/-- **For independent attempts that are each right with probability $p > 0$, made in rounds of
$k \ge 1$ until a round has a right attempt, the mean number of attempts is $k/(1 - (1 - p)^k)$,
between $1/p$ and $1/p + k - 1$: on average at most $k - 1$ attempts more than one after the
other.** Let $W_0, W_1, \dots$ be independent measurable random variables with the values true
(right) and false (wrong), each true with probability $p > 0$, and let $k \ge 1$. Round
$n = 0, 1, \dots$ consists of the attempts $nk, \dots, nk + k - 1$ and is made when all the attempts
of the $n$ earlier rounds are wrong; let
$A = \sum_{n \ge 0} k\, \mathbf 1\{W_j = \text{false for all } j < nk\}$ be the number of attempts
made, in $[0, \infty]$. Let $q = 1 - (1 - p)^k$, the probability that a round has a right attempt.

1. $E\,A = k/q$, a finite number.
2. $1/p \le k/q$.
3. $k/q \le 1/p + k - 1$.

Here $1/p$ is the mean number of attempts made one after the other, the case $k = 1$, and $p \le 1$
is not assumed: it holds for a probability. For $p = 1$ item 3 is an equality, $k/q = k$.

Source: item 1, which is $k$ times the mean $1/q$ of the number of rounds, is a case of the mean of
the geometric law: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble,
*Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS
Computational Biology 4(11) (2008), e1000213, Background, "Duration modeling" (not read;
unverified). The probability $q = 1 - (1 - p)^k$ that at least one of $k$ independent attempts is
right is the reliability of $k$ independent components in parallel: NIST/SEMATECH *e-Handbook of
Statistical Methods*, National Institute of Standards and Technology, 2012, §8.1.8.3 (not read;
unverified); R. E. Barlow and F. Proschan, *Statistical Theory of Reliability and Life Testing:
Probability Models*, Holt, Rinehart and Winston, 1975 (not read; unverified). Derived here: items 2
and 3, with their proofs. -/
theorem rounds_of_attempts {P : Measure Ω} {W : ℕ → Ω → Bool} (hW : ∀ j, Measurable (W j))
    (hind : iIndepFun W P) {p : ℝ} (hp : 0 < p) (hpW : ∀ j, P.real {ω | W j ω = true} = p)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, attemptsInRounds k W ω ∂P = ENNReal.ofReal (k / (1 - (1 - p) ^ k)) ∧
    1 / p ≤ k / (1 - (1 - p) ^ k) ∧ k / (1 - (1 - p) ^ k) ≤ 1 / p + (k - 1) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hp1 : p ≤ 1 := (hpW 0) ▸ measureReal_le_one
  obtain ⟨hq, hlow, hup⟩ := attempts_bounds hp hp1 hk
  refine ⟨?_, hlow, hup⟩
  have hfalse : ∀ j, P (W j ⁻¹' {false}) = ENNReal.ofReal (1 - p) := by
    intro j
    have hm : MeasurableSet {ω | W j ω = true} := hW j (measurableSet_singleton true)
    have hc : W j ⁻¹' {false} = {ω | W j ω = true}ᶜ := by
      ext ω
      simp
    rw [hc, prob_compl_eq_one_sub hm, ← ofReal_measureReal, hpW j,
      ENNReal.ofReal_sub 1 hp.le, ENNReal.ofReal_one]
  have hset : ∀ n : ℕ, MeasurableSet {ω | ∀ j < n * k, W j ω = false} ∧
      P {ω | ∀ j < n * k, W j ω = false} = ENNReal.ofReal (1 - p) ^ (n * k) := by
    intro n
    have he : {ω | ∀ j < n * k, W j ω = false} =
        ⋂ j ∈ Finset.range (n * k), W j ⁻¹' {false} := by
      ext ω
      simp
    rw [he]
    refine ⟨Finset.measurableSet_biInter _ fun j _ => hW j (measurableSet_singleton false), ?_⟩
    rw [hind.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton false)]
    simp only [hfalse, Finset.prod_const, Finset.card_range]
  have hlint : ∫⁻ ω, attemptsInRounds k W ω ∂P =
      ∑' n : ℕ, (k : ℝ≥0∞) * (ENNReal.ofReal (1 - p) ^ k) ^ n := by
    unfold attemptsInRounds
    rw [lintegral_tsum fun n => (measurable_const.indicator (hset n).1).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_indicator_const (hset n).1, (hset n).2, ← pow_mul, mul_comm n k]
  rw [hlint, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) k), ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), div_eq_mul_inv]

end MathlibExt.Probability.ParallelCopies
