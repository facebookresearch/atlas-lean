/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Trajectory
public import CSLibExt.MachineLearning.Bandit.TrackAndStopEvidence
public import CSLibExt.MachineLearning.Bandit.TrackAndStopStatistic
public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Tactic

/-!
# The Bernoulli Chernoff stopping rule for best-arm identification

On a bandit with $k \ge 2$ Bernoulli arms, run with any policy, Chernoff's stopping rule stops at
the first positive time $t$ at which one arm's signed generalized likelihood ratio against every
other arm exceeds $\log(2t(k-1)/\delta)$, and recommends that arm.

## Main statements

* `Cslib.MachineLearning.Bandit.TrackAndStop.chernoffTime`, `chernoffRecommendation`: the rule.
* `Cslib.MachineLearning.Bandit.TrackAndStop.chernoffRecommendation_error_le`: the probability of
  stopping with a suboptimal arm is at most $\delta$.
* `Cslib.MachineLearning.Bandit.TrackAndStop.chernoffTime_eq_top_of_neverPulled`: a trajectory that
  never pulls some arm never stops.

## References

* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual
  Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49 (2016),
  pp. 998–1027, <https://proceedings.mlr.press/v49/garivier16a.pdf>, §3.2 (PDF pp. 8–9 of 30), §4,
  Theorem 10 (PDF p. 10 of 30), Appendix C.1 (PDF pp. 25–26 of 30).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open MathlibExt.Probability.Statistics

namespace Cslib.MachineLearning.Bandit.TrackAndStop

variable {k : ℕ}

/-- **Bernoulli best-arm identification threshold.** With $k\ge2$ arms, risk $0<\delta<1$ and
$t\ge1$ observed rounds, the threshold is $\log(2(k-1)t/\delta)$ in nats. The formula uses
truncated natural subtraction in $k-1$ and total real division and logarithm outside this domain.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
Theorem 10 (PDF p. 10 of 30) (the threshold $\beta(t, \delta) = \log(2t(K - 1)/\delta)$ for
$\delta \in (0, 1)$); the source does not state values outside this domain. -/
noncomputable def bernoulliThreshold (k t : ℕ) (δ : ℝ) : ℝ :=
  Real.log (2 * ((k - 1 : ℕ) : ℝ) * t / δ)

/-- **Chernoff decision from Bernoulli counts.** Given a real $\beta$ and success and failure
counts $s_i, f_i$ for each arm $i$, return an arm $a$ such that the pair statistic
(`pairStatistic`) of the counts of $a$ against those of $b$ exceeds $\beta$ strictly for every
arm $b \ne a$, or no arm when there is none. If several arms qualify, one of them, fixed by
classical choice (`Classical.choose`), is returned.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the statistics $Z_{a,b}(t)$, the closed form (7) and the stopping rule (8));
the source does not state a choice among several qualifying arms. -/
noncomputable def chooseCounts (β : ℝ) (s f : Fin k → ℕ) : Option (Fin k) := by
  classical
  exact if h : ∃ a, ∀ b, b ≠ a → β < pairStatistic (s a) (f a) (s b) (f b)
    then some h.choose else none

private theorem chooseCounts_spec {β : ℝ} {s f : Fin k → ℕ} {a : Fin k}
    (ha : chooseCounts β s f = some a) :
    ∀ b, b ≠ a → β < pairStatistic (s a) (f a) (s b) (f b) := by
  classical
  unfold chooseCounts at ha
  split at ha
  · rename_i h
    cases Option.some.inj ha
    exact h.choose_spec
  · contradiction

/-- **Arm clearing the pairwise Chernoff threshold.** After a history of $t$ rounds, return an
arm $a$ whose signed pairwise Bernoulli log-likelihood ratio (`pairStatistic` of the success and
failure counts) against each $b\ne a$ is strictly above $\log(2(k-1)t/\delta)$, or no arm if
there is none, as in `chooseCounts`. Counts treat a reward of one as a success and any other
reward as a failure. The pair statistic is zero if either arm is unobserved.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the closed form (7) and the stopping rule (8)) and §4, Theorem 10 (PDF p. 10 of
30) (the threshold). -/
noncomputable def chernoffCandidate (δ : ℝ) {t : ℕ} (h : History k t) : Option (Fin k) :=
  chooseCounts (bernoulliThreshold k t δ) (fun i => successCount i h) (fun i => failCount i h)

private theorem measurable_candidate_event (δ : ℝ) (t : ℕ) (g : Option (Fin k) → Bool) :
    Measurable fun h : History k t => g (chernoffCandidate δ h) := by
  let counts (h : History k t) : (Fin k → ℕ) × (Fin k → ℕ) :=
    (fun i => successCount i h, fun i => failCount i h)
  have hm : Measurable counts := (measurable_pi_iff.mpr (fun i => measurable_successCount i)).prodMk
    (measurable_pi_iff.mpr (fun i => measurable_failCount i))
  let F (z : (Fin k → ℕ) × (Fin k → ℕ)) := g (chooseCounts (bernoulliThreshold k t δ) z.1 z.2)
  have hF : Measurable F := Measurable.of_discrete
  change Measurable (F ∘ counts)
  exact hF.comp hm

/-- **Chernoff stopping time for Bernoulli arms.** On an infinite trajectory, the first time
$t \ge 1$ at which the Chernoff candidate (`chernoffCandidate`) of the first $t$ rounds is an arm,
that is, at which one arm's signed statistic against every other arm exceeds
$\log(2(k-1)t/\delta)$. The time is infinite ($\top$) if no such round occurs.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the stopping time $\tau_\delta$ of the stopping rule (8)) and §4, Theorem 10
(PDF p. 10 of 30) (the threshold). -/
noncomputable def chernoffTime (k : ℕ) (δ : ℝ) : Trajectory k → WithTop ℕ :=
  hittingAfter (fun t ω => (chernoffCandidate δ (Trajectory.prefix t ω)).isSome) {true} 1

/-- **Observability of the Bernoulli Chernoff stopping rule.** For every real $\delta$, the Chernoff
stopping time is a stopping time for the observation filtration: for every $t$, the event that the
rule has stopped by round $t$ depends measurably on the first $t$ observed arm–reward pairs.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the stopping rule (8)); the source does not state this measurability. -/
theorem isStoppingTime_chernoffTime (δ : ℝ) : IsStoppingTime (observationFiltration k)
    (chernoffTime k δ) := by
  apply Adapted.isStoppingTime_hittingAfter _ (measurableSet_singleton true)
  intro t
  exact (measurable_candidate_event δ t Option.isSome).comp (comap_measurable (Trajectory.prefix t))

/-- **Recommendation of the Bernoulli Chernoff stopping rule.** On a trajectory whose Chernoff
stopping time (`chernoffTime`) is a finite $t$, the Chernoff candidate (`chernoffCandidate`) of
the first $t$ rounds; on a trajectory that never stops, no arm.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF pp. 8–9 of 30) (the stopping rule (8) and the final decision $\hat a_{\tau_\delta}$). -/
noncomputable def chernoffRecommendation (δ : ℝ) (ω : Trajectory k) : Option (Fin k) :=
  if h : chernoffTime k δ ω = ⊤ then none else
    chernoffCandidate δ (Trajectory.prefix ((chernoffTime k δ ω).untop h) ω)

/-- At a finite Chernoff stopping time $t$, the Chernoff recommendation is the Chernoff candidate
of the first $t$ rounds. -/
private theorem chernoffRecommendation_of_time_eq {δ : ℝ} {ω : Trajectory k} {t : ℕ}
    (h : chernoffTime k δ ω = t) :
    chernoffRecommendation δ ω = chernoffCandidate δ (Trajectory.prefix t ω) := by
  have hne : chernoffTime k δ ω ≠ ⊤ := by simp [h]
  rw [chernoffRecommendation, dite_eq_right hne, (WithTop.untop_eq_iff hne).mpr h, Nat.cast_id]

/-- **A finite Chernoff stop returns an arm.** For every real $\delta$ and every trajectory, the
Bernoulli Chernoff rule returns no arm if and only if its stopping time is infinite.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 9 of 30) (the final decision at $\tau_\delta$); the source does not state this
equivalence. -/
theorem chernoffRecommendation_eq_none_iff (δ : ℝ) (ω : Trajectory k) :
    chernoffRecommendation δ ω = none ↔ chernoffTime k δ ω = ⊤ := by
  classical
  by_cases h : chernoffTime k δ ω = ⊤
  · simp [chernoffRecommendation, h]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
    simp only [chernoffRecommendation_of_time_eq ht.symm, h, iff_false]
    have hh := hittingAfter_mem_set_of_ne_top (u := fun t (w : Trajectory k) =>
      (chernoffCandidate δ (Trajectory.prefix t w)).isSome) (s := {true}) (n := 1) (ω := ω) h
    rw [chernoffTime] at ht
    rw [← ht] at hh
    exact Option.isSome_iff_ne_none.mp hh

/-- **Measurable recommendation of the Bernoulli Chernoff test.** For every real $\delta$ and any
arm $a$, the event that the test stops and returns $a$ is measurable on the space of bandit
trajectories.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF pp. 8–9 of 30) (the stopping rule (8) and the final decision); the source does not state this
measurability. -/
theorem measurableSet_chernoffRecommendation (δ : ℝ) (a : Fin k) :
    MeasurableSet {ω : Trajectory k | chernoffRecommendation δ ω = some a} := by
  classical
  have heq : {ω : Trajectory k | chernoffRecommendation δ ω = some a} =
      ⋃ t : ℕ, {ω | chernoffTime k δ ω = ↑t} ∩
        {ω | chernoffCandidate δ (Trajectory.prefix t ω) = some a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    by_cases h : chernoffTime k δ ω = ⊤
    · simp [chernoffRecommendation, h]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
      rw [chernoffRecommendation_of_time_eq ht.symm, ← ht]
      simp
  rw [heq]
  apply MeasurableSet.iUnion
  intro t
  have h₁ := (observationFiltration k).le t _
    ((isStoppingTime_chernoffTime (k := k) δ).measurableSet_eq t)
  have h₂ := (measurable_candidate_event (k := k) δ t
    (fun r => decide (r = some a))).comp (Trajectory.measurable_prefix t)
  refine h₁.inter ?_
  simpa [Function.comp_def] using
    (measurableSet_eq_fun h₂ (measurable_const (a := true)))

private theorem recommendation_round {δ : ℝ} {ω : Trajectory k} {a : Fin k}
    (ha : chernoffRecommendation δ ω = some a) : ∃ t : ℕ, 0 < t ∧
      ∀ b, b ≠ a → bernoulliThreshold k t δ <
        pairStatistic (successCount a (Trajectory.prefix t ω)) (failCount a (Trajectory.prefix t ω))
          (successCount b (Trajectory.prefix t ω)) (failCount b (Trajectory.prefix t ω)) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
    (mt (chernoffRecommendation_eq_none_iff δ ω).mpr (by simp [ha]))
  rw [chernoffRecommendation_of_time_eq ht.symm] at ha
  refine ⟨t, ?_, chooseCounts_spec ha⟩
  change 1 ≤ t
  apply WithTop.coe_le_coe.mp
  rw [ht]
  exact le_hittingAfter (u := fun t v => (chernoffCandidate δ (Trajectory.prefix t v)).isSome)
    (s := {true}) (n := 1) ω


private lemma two_root_penalty {n m t : ℕ} (hnm : n + m ≤ t) :
    (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (m : ℝ)) ≤ 2 * t := by
  have h : (n : ℝ) + m ≤ t := by exact_mod_cast hnm
  nlinarith [sq_nonneg (Real.sqrt n - Real.sqrt m),
    Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma pair_pulls_le {t : ℕ} {a b : Fin k} (hab : a ≠ b) (h : History k t) :
    pullCount a h + pullCount b h ≤ t := by
  classical
  calc pullCount a h + pullCount b h = ∑ i ∈ ({a, b} : Finset (Fin k)), pullCount i h := by
         rw [Finset.sum_pair hab]
    _ ≤ ∑ i, pullCount i h := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = t := sum_pullCount h

private lemma lt_threshold_scale {k t : ℕ} {δ : ℝ} (hk : 2 ≤ k) (ht : 0 < t)
    (hδ : δ ∈ Set.Ioo 0 1) : 0 < bernoulliThreshold k t δ := by
  have hk₁ : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  apply Real.log_pos
  apply (lt_div_iff₀ hδ.1).mpr
  nlinarith [mul_le_mul hk₁ ht₁ zero_le_one (by positivity : 0 ≤ ((k - 1 : ℕ) : ℝ)), hδ.2]

private lemma cross_of_pair_bound {δ z v : ℝ} {t : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hδ : 0 < δ)
    (hz : bernoulliThreshold k t δ < z) (h : Real.exp z ≤ (2 * t) * v) :
    ((k - 1 : ℕ) : ℝ) / δ ≤ v := by
  have hct : 0 < 2 * (t : ℝ) := by positivity
  have hkpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hpos : 0 < 2 * ((k - 1 : ℕ) : ℝ) * t / δ := by positivity
  have hz' := Real.exp_lt_exp.mpr hz
  rw [bernoulliThreshold, Real.exp_log hpos] at hz'
  apply le_of_mul_le_mul_left _ hct
  calc 2 * (t : ℝ) * (((k - 1 : ℕ) : ℝ) / δ) = 2 * ((k - 1 : ℕ) : ℝ) * t / δ := by ring
    _ ≤ 2 * t * v := hz'.le.trans h


private lemma pair_mass_penalty {x y q r d e : ℝ} {n m t : ℕ} (hnm : n + m ≤ t)
    (hy : 0 ≤ y) (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : 0 < d) (he : 0 < e)
    (hx₁ : x ≤ 2 * Real.sqrt n * q) (hx₂ : y ≤ 2 * Real.sqrt m * r) :
    x * y / (d * e) ≤ 2 * t * (q / d * (r / e)) := by
  rw [← mul_div_mul_comm, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_pos hd he).le
  calc x * y ≤ (2 * Real.sqrt n * q) * (2 * Real.sqrt m * r) :=
         mul_le_mul hx₁ hx₂ hy (by positivity)
    _ = ((2 * Real.sqrt n) * (2 * Real.sqrt m)) * (q * r) := by ring
    _ ≤ (2 * t) * (q * r) := mul_le_mul_of_nonneg_right (two_root_penalty hnm) (mul_nonneg hq hr)

private lemma div_risk_threshold (k : ℕ) (δ : ℝ) :
    1 / (δ / ((k - 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) / δ := by
  rw [one_div, inv_div]

private lemma wrong_recommendation_le_of_pairCrossings {δ : ℝ} (hk : 2 ≤ k)
    {P : Measure (Trajectory k)} [IsProbabilityMeasure P] (best : Fin k)
    (E : Fin k → Set (Trajectory k))
    (hsub : ∀ a ≠ best, ∀ ω, chernoffRecommendation δ ω = some a → ω ∈ E a)
    (hE : ∀ a ≠ best, P.real (E a) ≤ δ / ((k - 1 : ℕ) : ℝ)) :
    P.real {ω | ∃ a : Fin k, a ≠ best ∧ chernoffRecommendation δ ω = some a} ≤ δ := by
  classical
  let arms := (Finset.univ : Finset (Fin k)).erase best
  have hkpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hc : arms.card = k - 1 := by simp [arms]
  calc P.real {ω | ∃ a : Fin k, a ≠ best ∧ chernoffRecommendation δ ω = some a}
      ≤ P.real (⋃ a ∈ arms, E a) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨a, ha, hω⟩
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩,
          hsub a ha ω hω⟩
    _ ≤ ∑ a ∈ arms, P.real (E a) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ arms, δ / ((k - 1 : ℕ) : ℝ) := Finset.sum_le_sum fun a ha =>
      hE a (Finset.mem_erase.mp ha).1
    _ = δ := by rw [Finset.sum_const, nsmul_eq_mul, hc]; field_simp


/-- **An unobserved arm prevents a Bernoulli Chernoff stop.** For at least two arms and
$0<\delta<1$, if a trajectory never samples a particular arm, its Chernoff stopping time is
infinite.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the closed form (7) and the stopping rule (8)); the source does not state this
case. -/
theorem chernoffTime_eq_top_of_neverPulled {k : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (b : Fin k) (ω : Trajectory k)
    (hnever : ∀ t, pullCount b (Trajectory.prefix t ω) = 0) : chernoffTime k δ ω = ⊤ := by
  classical
  apply (chernoffRecommendation_eq_none_iff δ ω).mp
  cases hr : chernoffRecommendation δ ω with
  | none => rfl
  | some a =>
    exfalso
    obtain ⟨t, ht, h⟩ := recommendation_round hr
    have hz : successCount b (Trajectory.prefix t ω) + failCount b (Trajectory.prefix t ω) = 0 :=
      (successCount_add_failCount b (Trajectory.prefix t ω)).trans (hnever t)
    have hp := lt_threshold_scale hk ht hδ
    by_cases hab : a = b
    · subst a
      let b₀ : Fin k := ⟨0, by omega⟩
      let b₁ : Fin k := ⟨1, by omega⟩
      have hex : ∃ c : Fin k, c ≠ b := by
        by_cases h₀ : b₀ = b
        · exact ⟨b₁, by rw [← h₀]; intro hh; exact Nat.one_ne_zero (congrArg Fin.val hh)⟩
        · exact ⟨b₀, h₀⟩
      obtain ⟨c, hc⟩ := hex
      exact (Nat.ne_of_gt (empiricalMean_lt_of_pairStatistic_pos ((hp.trans (h c hc)))).1) hz
    · have hb := (empiricalMean_lt_of_pairStatistic_pos (hp.trans (h b (Ne.symm hab)))).2.1
      exact (Nat.ne_of_gt hb) hz


/-- **Error probability of the Bernoulli Chernoff stopping rule.** Consider $k\ge2$ arms whose
reward laws give mass $p_i$ to $1$ and $1-p_i$ to $0$, with $0<p_i<1$, and an arm $a^*$ with
$p_i<p_{a^*}$ for every $i\ne a^*$. Use any policy that draws its next arm from a probability
kernel on the observed past. For $0<\delta<1$, stop the first time $t\ge1$ one arm's signed
pairwise log-likelihood ratios against every competitor strictly exceed $\log(2t(k-1)/\delta)$
and return that arm (`chernoffRecommendation`). Under the law of the infinite trajectory, the
probability that the procedure stops at a finite time and returns an arm other than $a^*$ is at
most $\delta$. No stopping or sampling-proportion convergence assumption is imposed.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
Theorem 10 (PDF p. 10 of 30), with the Chernoff rule (7)–(8) of §3.2 (PDF p. 8 of 30) and the
proof in Appendix C.1 (PDF pp. 25–26 of 30); the almost-sure stopping in Proposition 13 (PDF p. 11
of 30) assumes that the sampling proportions converge almost surely to the optimal proportions. -/
theorem chernoffRecommendation_error_le {k : ℕ} (hk : 2 ≤ k)
    (ν : StochasticBandit k) (π : Policy k)
    {p : Fin k → unitInterval} (hν : ∀ i, ν.law i = bernoulliMeasure (1 : ℝ) 0 (p i))
    (hp : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1) (best : Fin k) (hbest : ∀ i ≠ best, p i < p best)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (trajectoryLaw ν π).real
      {ω | ∃ a : Fin k, a ≠ best ∧ chernoffRecommendation δ ω = some a} ≤ δ := by
  classical
  let γ : ℝ := δ / ((k - 1 : ℕ) : ℝ)
  have hkpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hγ : 0 < γ := div_pos hδ.1 hkpos
  let E (a : Fin k) : Set (Trajectory k) :=
    {ω | ∃ t : ℕ, 1 / γ ≤ evidenceProcess ktMass p {a, best} t ω}
  apply wrong_recommendation_le_of_pairCrossings hk best E
  · intro a ha ω hω
    obtain ⟨t, ht, hwin⟩ := recommendation_round hω
    let h := Trajectory.prefix t ω
    let sc := fun i => successCount i h
    let fc := fun i => failCount i h
    have hstat := hwin best ha.symm
    have hpZ : 0 < pairStatistic (sc a) (fc a) (sc best) (fc best) :=
      (lt_threshold_scale hk ht hδ).trans hstat
    have htot (i) : sc i + fc i = pullCount i h :=
      successCount_add_failCount i h
    have hna : 0 < sc a + fc a := (empiricalMean_lt_of_pairStatistic_pos hpZ).1
    have hnb : 0 < sc best + fc best := (empiricalMean_lt_of_pairStatistic_pos hpZ).2.1
    have hnm : sc a + fc a + (sc best + fc best) ≤ t := by
      rw [htot, htot]; exact pair_pulls_le ha h
    let d (i : Fin k) := (p i : ℝ) ^ (sc i) * (1 - (p i : ℝ)) ^ (fc i)
    have hd (i) : 0 < d i := mul_pos (pow_pos (hp i).1 _) (pow_pos (sub_pos.mpr (hp i).2) _)
    have hbound : Real.exp (pairStatistic (sc a) (fc a) (sc best) (fc best)) ≤
        bernoulliMaxLik (sc a) (fc a) * bernoulliMaxLik (sc best) (fc best) / (d a * d best) :=
      exp_pairStatistic_le (hp a).1 (hbest a ha).le (hp best).2 _ _ _ _
    have hmax (i : Fin k) (hn : 0 < sc i + fc i) : bernoulliMaxLik (sc i) (fc i) ≤
        2 * Real.sqrt (sc i + fc i : ℕ) * ktMass (sc i) (fc i) := by
      exact bernoulliLikelihood_le_ktMass (empiricalMean (sc i) (fc i)).property (sc i) (fc i) hn
    have hbound' := hbound.trans (pair_mass_penalty hnm (bernoulliMaxLik_pos _ _).le
      (ktMass_pos _ _).le (ktMass_pos _ _).le (hd a) (hd best) (hmax a hna) (hmax best hnb))
    refine ⟨t, ?_⟩
    rw [show 1 / γ = ((k - 1 : ℕ) : ℝ) / δ by exact div_risk_threshold k δ]
    apply cross_of_pair_bound hk ht hδ.1 hstat
    simpa [evidenceProcess, countMassEvidence, countMassRatio, Finset.prod_pair ha,
      sc, fc, h, d] using hbound'
  · intro a _
    exact trajectoryLaw_real_exists_le_evidenceProcess ν π hν hp
      ⟨ktMass_zero_zero, ktMass_pos, ktMass_succ_add⟩ {a, best} hγ

end Cslib.MachineLearning.Bandit.TrackAndStop
