/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CompetingExponentialClocks

import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Reliability.FailureRate
import MathlibExt.Probability.Reliability.FiniteSystemReliability

/-!
# A second copy of a task, started after a delay

An answer usually comes soon, but sometimes it takes very long. One can start a second, independent
copy of the same request when the first has not answered after a time $d$, and take the answer that
comes first; both copies are then stopped at no cost. How much time does this save, and what does it
cost? Fix $d \ge 0$ and let $T$ be the time that one attempt needs, nonnegative and integrable, with
survival function $S(t) = P(T > t)$, and let $T_1, T_2$ be two independent copies of $T$. The answer
comes at $N = \min(T_1, d + T_2)$, and the two copies use the work $W = N + \max(N - d, 0)$. Then
$P(N > t) = S(t)\, S(t - d)$, the second copy is started with probability $S(d)$, and
$E\,W = E\,T + \int_d^\infty S(t)\,(2 S(t - d) - 1)\, dt$. When the failure rate does not increase,
the second copy pays for itself for every delay: $E\,W \le E\,T$, and the answer comes no later than
with one copy. When it does not decrease and $T > 0$ almost surely, the copy saves no work on
average: $E\,W \ge E\,T$. For exponential times the work is the same for every delay.

* `answerTime`: the time $\min(T_1, d + T_2)$ of the answer.
* `copyWork`: the work $N + \max(N - d, 0)$ of the two copies.
* `time_with_second_copy`: for two independent copies, $P(N > t) = S(t)\, S(t - d)$ for all real $t$
  and $d$, and the second copy is started with probability $S(d)$; for nonnegative integrable times
  and $d \ge 0$, $E\,N = E\,T - \int_d^\infty S(t)(1 - S(t - d))\, dt \le E\,T$, and the second copy
  does on average the work $\int_d^\infty S(t)\, S(t - d)\, dt$.
* `work_with_second_copy`: for nonnegative integrable times and $d \ge 0$,
  $E\,W = E\,T + \int_d^\infty S(t)\,(2 S(t - d) - 1)\, dt$.
* `second_copy_and_failure_rate`: for nonnegative integrable times and every $d \ge 0$,
  $E\,W \le E\,T$ if the failure rate does not increase, and $E\,W \ge E\,T$ if it does not decrease
  and $T > 0$ almost surely.
* `exponential_second_copy`: for exponential times of rate $r > 0$ and every $d \ge 0$,
  $E\,W = E\,T = 1/r$ and $E\,N = (1 - e^{-r d}/2)/r$.

**Reading.** A second copy after the delay $d$ is started with probability $S(d)$, and it cuts the
long waits. The answer never comes later than with one copy, for every law, and the two copies use
on average no more work than one when long waits announce longer waits, a failure rate that does not
increase. For a time equal to $1$ with probability $9/10$ and to $1000$ with probability $1/10$, of
mean $100.9$, a second copy after $d = 1$ is started with probability $1/10$; the answer then comes
after $11.08$ on average for the work $21.16$, while two copies started together give the time
$10.99$ for the work $21.98$. For $u = 1/2$ the ratio $S(s + u)/S(s)$ of this law is $1$ at $s = 0$,
$1/10$ at $s = 3/5$ and $1$ at $s = 1$, so its failure rate neither increases nor decreases: the
condition on the failure rate is sufficient, not necessary. With a failure rate that does not
decrease and $T > 0$ almost surely, the copy saves no work on average, and it can cost work: for a
time that is always $\tau > 0$ and a delay $0 \le d < \tau$, the answer still comes at $\tau$ and
the work is $2 \tau - d$. For exponential times the second copy saves the time $e^{-r d}/(2 r)$ on
average at no cost in work. Not claimed: the best delay, more than two copies, a cost of starting or
stopping a copy, or copies that depend on each other.

## References

* W. Weibull, *A statistical distribution function of wide applicability*, J. Appl. Mech. 18 (1951),
  293–297 (not read; unverified).
* NIST/SEMATECH *e-Handbook of Statistical Methods*, §§8.1.8.2–3 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.SecondCopyAfterADelay

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The time at which the first of two copies ends, the second started after the delay $d$.** For
a real number $d$ and real numbers $T_1(\omega), T_2(\omega)$, the times that two copies of a task
need for the outcome $\omega$, the answer time is $\min(T_1(\omega), d + T_2(\omega))$: the first
copy starts at $0$ and the second at $d$.

Source: introduced here. -/
noncomputable def answerTime (d : ℝ) (T₁ T₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  min (T₁ ω) (d + T₂ ω)

/-- **The work of two copies, the second started after the delay $d$, both stopped when the first
one ends.** For a real number $d$ and real numbers $T_1(\omega), T_2(\omega)$, with the answer time
$N = \min(T_1(\omega), d + T_2(\omega))$, the work is $N + \max(N - d, 0)$: the first copy runs
until $N$, and the second from $d$ until $N$ when $N > d$.

Source: introduced here. -/
noncomputable def copyWork (d : ℝ) (T₁ T₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  answerTime d T₁ T₂ ω + max (answerTime d T₁ T₂ ω - d) 0

-- A variable with the law `ν` exceeds `t` with the probability `ν (t, ∞)`.
private theorem measureReal_lt_of_hasLaw {P : Measure Ω} {ν : Measure ℝ} {X : Ω → ℝ}
    (hX : Measurable X) (h : HasLaw X ν P) (t : ℝ) :
    P.real {ω | t < X ω} = ν.real (Ioi t) := by
  rw [← h.map_eq, map_measureReal_apply hX measurableSet_Ioi]
  rfl

-- The survival function of a finite law on the real line is antitone, hence measurable.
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

-- Below `0` the survival function of a law on `[0, ∞)` is `1`.
private theorem survival_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : s < 0) : ν.real (Ioi s) = 1 := by
  have h0 : ν (Ioi s)ᶜ = 0 := by
    rw [compl_Ioi]
    exact measure_mono_null (fun x (hx : x ≤ s) => show ¬ 0 ≤ x from fun h => by linarith)
      (ae_iff.1 hν)
  rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ioi).1 h0, ENNReal.toReal_one]

-- A function on `(0, ∞)` shifted by `d` has the integral of the function on `(d, ∞)`.
private theorem setIntegral_Ioi_comp_add (g : ℝ → ℝ) (d : ℝ) :
    ∫ u in Ioi 0, g (u + d) = ∫ t in Ioi d, g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h : (Ioi (0 : ℝ)).indicator (fun u => g (u + d)) = fun u => (Ioi d).indicator g (u + d) := by
    funext u
    have hu : d < u + d ↔ 0 < u := ⟨fun h => by linarith, fun h => by linarith⟩
    simp only [indicator, mem_Ioi, hu]
  rw [h, integral_add_right_eq_self (fun t => (Ioi d).indicator g t) d]

-- A function that vanishes below `d ≥ 0` has the same integral on `(0, ∞)` and on `(d, ∞)`.
private theorem setIntegral_Ioi_zero_eq {f : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ t, 0 ≤ t → t < d → f t = 0) :
    ∫ t in Ioi 0, f t = ∫ t in Ioi d, f t := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici (Ici_subset_Ici.2 hd)
    fun t ht => hf t ht.1 (not_le.1 ht.2)

-- A measurable function bounded by the survival function is integrable on `(0, ∞)`.
private theorem integrableOn_of_le_survival {ν : Measure ℝ}
    (hS : IntegrableOn (fun t => ν.real (Ioi t)) (Ioi 0)) {g : ℝ → ℝ} (hg : Measurable g)
    (hle : ∀ t, |g t| ≤ ν.real (Ioi t)) : IntegrableOn g (Ioi 0) :=
  hS.mono' hg.aestronglyMeasurable (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hle t)

-- The first answer, and the work of the second copy, are integrable and nonnegative.
private theorem integrable_parts {P : Measure Ω} {ν : Measure ℝ}
    {T₁ T₂ : Ω → ℝ} (h₁ : Measurable T₁) (h₂ : Measurable T₂) (hl₁ : HasLaw T₁ ν P)
    (hl₂ : HasLaw T₂ ν P) (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hint : Integrable (fun x => x) ν) {d : ℝ}
    (hd : 0 ≤ d) :
    Integrable T₁ P ∧ Integrable (answerTime d T₁ T₂) P ∧
      Integrable (fun ω => max (answerTime d T₁ T₂ ω - d) 0) P ∧
      (∀ᵐ ω ∂P, 0 ≤ answerTime d T₁ T₂ ω) ∧ Measurable (answerTime d T₁ T₂) := by
  have hpos : ∀ {X : Ω → ℝ}, HasLaw X ν P → ∀ᵐ ω ∂P, 0 ≤ X ω := fun hl =>
    ae_of_ae_map hl.aemeasurable (p := fun x => 0 ≤ x) (by rw [hl.map_eq]; exact hν)
  have hT1 : Integrable T₁ P :=
    (integrable_map_measure (f := T₁) (g := fun x : ℝ => x)
      (by rw [hl₁.map_eq]; exact hint.aestronglyMeasurable) h₁.aemeasurable).mp
      (by rw [hl₁.map_eq]; exact hint)
  have hNm : Measurable (answerTime d T₁ T₂) := h₁.min (measurable_const.add h₂)
  have hN0 : ∀ᵐ ω ∂P, 0 ≤ answerTime d T₁ T₂ ω := by
    filter_upwards [hpos hl₁, hpos hl₂] with ω h1 h2
    exact le_min h1 (by linarith)
  have hN : Integrable (answerTime d T₁ T₂) P := by
    refine hT1.mono' hNm.aestronglyMeasurable ?_
    filter_upwards [hN0] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
    exact min_le_left _ _
  refine ⟨hT1, hN, ?_, hN0, hNm⟩
  refine hN.mono' ((hNm.sub measurable_const).max measurable_const).aestronglyMeasurable ?_
  filter_upwards [hN0] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) hω

/-- **For two independent copies with the law $\nu$, the second started after the delay $d$, the
answer comes later than $t$ with probability $S(t)\, S(t - d)$, where $S(t) = \nu((t, \infty))$; for
nonnegative integrable times and $d \ge 0$ its mean is
$E\,T - \int_d^\infty S(t)(1 - S(t - d))\, dt \le E\,T$, and the mean work of the second copy is
$\int_d^\infty S(t)\, S(t - d)\, dt$.** Let $\nu$ be a law on the real line, the law of the time $T$
that one attempt at a task needs (a time or a number of tokens), with survival function
$S(t) = \nu((t, \infty)) = P(T > t)$. Let $T_1, T_2$ be independent measurable random variables on a
probability space, each with the law $\nu$: the times of two copies of the task. The first copy
starts at time $0$, and the second at the delay $d$, if the first has not ended by then. The answer
comes at the first end $N = \min(T_1, d + T_2)$; both copies are then stopped at no cost, so that
they use together the work $W = N + \max(N - d, 0)$, where $\max(N - d, 0)$ is the work of the
second copy.

1. $P(N > t) = S(t)\, S(t - d)$ for all real $t$ and $d$.
2. If $T_1 \le d$, the second copy does no work: $\max(N - d, 0) = 0$.
3. The second copy is started, $T_1 > d$, with probability $S(d)$.

Assume now that $T \ge 0$ almost surely, that $E\,T$ is finite and that $d \ge 0$.

4. $P(N > t) = S(t)$ for $t < d$.
5. $N$ is integrable.
6. $E\,N = E\,T - \int_{(d, \infty)} S(t)\,(1 - S(t - d))\, dt$.
7. $E\,N \le E\,T$.
8. $E \max(N - d, 0) = \int_{(d, \infty)} S(t)\, S(t - d)\, dt$.

Items 1 to 3 need no sign condition.

Source: derived here, except that item 1 is a case of the weakest-link product for independent
links, with the strengths $T_1$ and $d + T_2$: W. Weibull, *A statistical distribution function of
wide applicability*, J. Appl. Mech. 18 (1951), 293–297 (not read; unverified); and for $t \ge 0$ a
case of the reliability of two independent components in series, with the lifetimes $T_1$ and
$d + T_2$: NIST/SEMATECH *e-Handbook of Statistical Methods*, §§8.1.8.2–3 (not read; unverified). -/
theorem time_with_second_copy {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    {T₁ T₂ : Ω → ℝ} (h₁ : Measurable T₁) (h₂ : Measurable T₂) (hl₁ : HasLaw T₁ ν P)
    (hl₂ : HasLaw T₂ ν P) (hind : IndepFun T₁ T₂ P) (d : ℝ) :
    (∀ t, P.real {ω | t < answerTime d T₁ T₂ ω} = ν.real (Ioi t) * ν.real (Ioi (t - d))) ∧
    (∀ ω, T₁ ω ≤ d → max (answerTime d T₁ T₂ ω - d) 0 = 0) ∧
    P.real {ω | d < T₁ ω} = ν.real (Ioi d) ∧
    ((∀ᵐ x ∂ν, 0 ≤ x) → Integrable (fun x => x) ν → 0 ≤ d →
      (∀ t < d, P.real {ω | t < answerTime d T₁ T₂ ω} = ν.real (Ioi t)) ∧
      Integrable (answerTime d T₁ T₂) P ∧
      ∫ ω, answerTime d T₁ T₂ ω ∂P =
        ∫ x, x ∂ν - ∫ t in Ioi d, ν.real (Ioi t) * (1 - ν.real (Ioi (t - d))) ∧
      ∫ ω, answerTime d T₁ T₂ ω ∂P ≤ ∫ x, x ∂ν ∧
      ∫ ω, max (answerTime d T₁ T₂ ω - d) 0 ∂P =
        ∫ t in Ioi d, ν.real (Ioi t) * ν.real (Ioi (t - d))) := by
  have hsurv : ∀ t, P.real {ω | t < answerTime d T₁ T₂ ω} =
      ν.real (Ioi t) * ν.real (Ioi (t - d)) := by
    intro t
    have hset : {ω | t < answerTime d T₁ T₂ ω} = T₁ ⁻¹' Ioi t ∩ T₂ ⁻¹' Ioi (t - d) := by
      ext ω
      simp only [answerTime, mem_ofPred_eq, lt_min_iff, mem_inter_iff, mem_preimage, mem_Ioi]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi
      measurableSet_Ioi, ENNReal.toReal_mul]
    have e1 : (P (T₁ ⁻¹' Ioi t)).toReal = ν.real (Ioi t) := measureReal_lt_of_hasLaw h₁ hl₁ t
    have e2 : (P (T₂ ⁻¹' Ioi (t - d))).toReal = ν.real (Ioi (t - d)) :=
      measureReal_lt_of_hasLaw h₂ hl₂ (t - d)
    rw [e1, e2]
  refine ⟨hsurv, fun ω hω => max_eq_right (by
    have : answerTime d T₁ T₂ ω ≤ d := (min_le_left _ _).trans hω
    linarith), measureReal_lt_of_hasLaw h₁ hl₁ d, fun hν hint hd => ?_⟩
  have : IsProbabilityMeasure ν := hl₁.isProbabilityMeasure_iff.1 ‹_›
  obtain ⟨hT1, hN, hM, hN0, hNm⟩ := integrable_parts h₁ h₂ hl₁ hl₂ hν hint hd
  obtain ⟨hSi, hET⟩ := survival_integral hν hint
  have hS0 : ∀ t, 0 ≤ ν.real (Ioi t) := fun t => measureReal_nonneg
  have hS1 : ∀ t, ν.real (Ioi t) ≤ 1 := fun t => measureReal_le_one
  have hmS := measurable_survival ν
  have hmSd : Measurable fun t => ν.real (Ioi (t - d)) :=
    hmS.comp (measurable_id.sub measurable_const)
  have hprod : IntegrableOn (fun t => ν.real (Ioi t) * ν.real (Ioi (t - d))) (Ioi 0) :=
    integrableOn_of_le_survival hSi (hmS.mul hmSd) fun t => by
      rw [abs_of_nonneg (mul_nonneg (hS0 t) (hS0 _))]
      exact mul_le_of_le_one_right (hS0 t) (hS1 _)
  have hgap : IntegrableOn (fun t => ν.real (Ioi t) * (1 - ν.real (Ioi (t - d)))) (Ioi 0) :=
    integrableOn_of_le_survival hSi (hmS.mul (measurable_const.sub hmSd)) fun t => by
      rw [abs_of_nonneg (mul_nonneg (hS0 t) (by linarith [hS1 (t - d)]))]
      exact mul_le_of_le_one_right (hS0 t) (by linarith [hS0 (t - d)])
  have hEN : ∫ ω, answerTime d T₁ T₂ ω ∂P =
      ∫ t in Ioi 0, ν.real (Ioi t) * ν.real (Ioi (t - d)) := by
    rw [hN.integral_eq_integral_meas_lt hN0]
    simp only [hsurv]
  have hsplit : ∫ t in Ioi 0, ν.real (Ioi t) * ν.real (Ioi (t - d)) =
      (∫ t in Ioi 0, ν.real (Ioi t)) -
        ∫ t in Ioi 0, ν.real (Ioi t) * (1 - ν.real (Ioi (t - d))) := by
    rw [← integral_sub hSi hgap]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hzero : ∫ t in Ioi 0, ν.real (Ioi t) * (1 - ν.real (Ioi (t - d))) =
      ∫ t in Ioi d, ν.real (Ioi t) * (1 - ν.real (Ioi (t - d))) :=
    setIntegral_Ioi_zero_eq hd fun t _ htd => by
      rw [survival_eq_one hν (by linarith : t - d < 0)]
      ring
  refine ⟨fun t ht => ?_, hN, ?_, ?_, ?_⟩
  · rw [hsurv t, survival_eq_one hν (by linarith : t - d < 0), mul_one]
  · rw [hEN, hsplit, hzero, hET]
  · calc ∫ ω, answerTime d T₁ T₂ ω ∂P ≤ ∫ ω, T₁ ω ∂P :=
          integral_mono hN hT1 fun ω => min_le_left _ _
      _ = ∫ x, x ∂ν := hl₁.integral_eq
  · have hM0 : ∀ᵐ ω ∂P, 0 ≤ max (answerTime d T₁ T₂ ω - d) 0 :=
      ae_of_all _ fun ω => le_max_right _ _
    rw [hM.integral_eq_integral_meas_lt hM0]
    have hev : ∀ u ∈ Ioi (0 : ℝ), P.real {ω | u < max (answerTime d T₁ T₂ ω - d) 0} =
        (fun t => ν.real (Ioi t) * ν.real (Ioi (t - d))) (u + d) := by
      intro u hu
      have hset : {ω | u < max (answerTime d T₁ T₂ ω - d) 0} =
          {ω | u + d < answerTime d T₁ T₂ ω} := by
        ext ω
        simp only [mem_ofPred_eq, lt_max_iff]
        constructor
        · rintro (h | h)
          · linarith
          · exact absurd h (not_lt.2 (le_of_lt hu))
        · intro h
          exact Or.inl (by linarith)
      rw [hset, hsurv]
    rw [setIntegral_congr_fun measurableSet_Ioi hev]
    exact setIntegral_Ioi_comp_add (fun t => ν.real (Ioi t) * ν.real (Ioi (t - d))) d

/-- **For two independent copies of nonnegative integrable times with the law $\nu$, the second
started after the delay $d \ge 0$ and both stopped when the first one ends, the mean work is
$E\,T + \int_d^\infty S(t)\,(2 S(t - d) - 1)\, dt$, where $S(t) = \nu((t, \infty))$.** Let $\nu$ be
a law on the real line, the law of the time $T$ that one attempt at a task needs (a time or a number
of tokens), with survival function $S(t) = \nu((t, \infty)) = P(T > t)$. Let $T_1, T_2$ be
independent measurable random variables on a probability space, each with the law $\nu$: the times
of two copies of the task. The first copy starts at time $0$, and the second at the delay $d$, if
the first has not ended by then. The answer comes at the first end $N = \min(T_1, d + T_2)$; both
copies are then stopped at no cost, so that they use together the work $W = N + \max(N - d, 0)$,
where $\max(N - d, 0)$ is the work of the second copy. Assume that $T \ge 0$ almost surely, that
$E\,T$ is finite and that $d \ge 0$.

1. $W$ is integrable.
2. $E\,W = E\,T + \int_{(d, \infty)} S(t)\,(2 S(t - d) - 1)\, dt$.

So the two copies use on average at most the work of one attempt exactly when the integral is at
most $0$.

Source: derived here. -/
theorem work_with_second_copy {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    {T₁ T₂ : Ω → ℝ} (h₁ : Measurable T₁) (h₂ : Measurable T₂) (hl₁ : HasLaw T₁ ν P)
    (hl₂ : HasLaw T₂ ν P) (hind : IndepFun T₁ T₂ P) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hint : Integrable (fun x => x) ν) {d : ℝ} (hd : 0 ≤ d) :
    Integrable (copyWork d T₁ T₂) P ∧
    ∫ ω, copyWork d T₁ T₂ ω ∂P =
      ∫ x, x ∂ν + ∫ t in Ioi d, ν.real (Ioi t) * (2 * ν.real (Ioi (t - d)) - 1) := by
  have : IsProbabilityMeasure ν := hl₁.isProbabilityMeasure_iff.1 ‹_›
  obtain ⟨-, hN, hM, -, -⟩ := integrable_parts h₁ h₂ hl₁ hl₂ hν hint hd
  obtain ⟨-, -, -, h⟩ := time_with_second_copy h₁ h₂ hl₁ hl₂ hind d
  obtain ⟨-, -, hEN, -, hEM⟩ := h hν hint hd
  obtain ⟨hSi, -⟩ := survival_integral hν hint
  have hS0 : ∀ t, 0 ≤ ν.real (Ioi t) := fun t => measureReal_nonneg
  have hS1 : ∀ t, ν.real (Ioi t) ≤ 1 := fun t => measureReal_le_one
  have hmS := measurable_survival ν
  have hmSd : Measurable fun t => ν.real (Ioi (t - d)) :=
    hmS.comp (measurable_id.sub measurable_const)
  have hSid : IntegrableOn (fun t => ν.real (Ioi t)) (Ioi d) := hSi.mono_set (Ioi_subset_Ioi hd)
  have hprod : IntegrableOn (fun t => ν.real (Ioi t) * ν.real (Ioi (t - d))) (Ioi d) :=
    hSid.mono' (hmS.mul hmSd).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (hS0 _))]
      exact mul_le_of_le_one_right (hS0 t) (hS1 _))
  have hgap : IntegrableOn (fun t => ν.real (Ioi t) * (1 - ν.real (Ioi (t - d)))) (Ioi d) :=
    hSid.mono' (hmS.mul (measurable_const.sub hmSd)).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (by linarith [hS1 (t - d)]))]
      exact mul_le_of_le_one_right (hS0 t) (by linarith [hS0 (t - d)]))
  have hW : copyWork d T₁ T₂ = fun ω => answerTime d T₁ T₂ ω + max (answerTime d T₁ T₂ ω - d) 0 :=
    rfl
  refine ⟨hW ▸ hN.add hM, ?_⟩
  rw [hW, integral_add hN hM, hEN, hEM]
  have hc : ∫ t in Ioi d, ν.real (Ioi t) * (2 * ν.real (Ioi (t - d)) - 1) =
      (∫ t in Ioi d, ν.real (Ioi t) * ν.real (Ioi (t - d))) -
        ∫ t in Ioi d, ν.real (Ioi t) * (1 - ν.real (Ioi (t - d))) := by
    rw [← integral_sub hprod hgap]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [hc]
  ring

-- If the ratio `S (u + d) / S u` does not decrease where `S > 0`, the factor `2 S u - 1`, which
-- changes its sign once, can be compared with a constant multiple of `S u`.
private theorem crossing_bound_mono {S : ℝ → ℝ} (hanti : Antitone S) (h0 : ∀ t, 0 ≤ S t)
    {d : ℝ} (hd : 0 ≤ d) (hmono : MonotoneOn (fun s => S (s + d) / S s) {s | 0 ≤ s ∧ 0 < S s}) :
    ∃ c, 0 ≤ c ∧ ∀ u, 0 ≤ u → S (u + d) * (2 * S u - 1) ≤ c * (S u * (2 * S u - 1)) := by
  set A := {u | 0 ≤ u ∧ 1 / 2 ≤ S u}
  have hle : ∀ u, S (u + d) ≤ S u := fun u => hanti (by linarith)
  by_cases hA : A.Nonempty
  · have hbdd : BddAbove ((fun s => S (s + d) / S s) '' A) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (div_le_one (by linarith [hu.2])).2 (hle u)
    refine ⟨sSup ((fun s => S (s + d) / S s) '' A), ?_, fun u hu => ?_⟩
    · obtain ⟨u₀, hu₀⟩ := hA
      exact (div_nonneg (h0 _) (h0 _)).trans (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
    · set c := sSup ((fun s => S (s + d) / S s) '' A)
      by_cases hS : 1 / 2 ≤ S u
      · have hpos : 0 < S u := by linarith
        have hρ : S (u + d) / S u ≤ c := le_csSup hbdd ⟨u, ⟨hu, hS⟩, rfl⟩
        have h1 : S (u + d) ≤ c * S u := (div_le_iff₀ hpos).1 hρ
        have hg : 0 ≤ 2 * S u - 1 := by linarith
        nlinarith
      · push Not at hS
        have hg : 2 * S u - 1 < 0 := by linarith
        rcases (h0 u).lt_or_eq with hpos | hzero
        · have hρ : c ≤ S (u + d) / S u := by
            refine csSup_le (hA.image _) ?_
            rintro _ ⟨v, ⟨hv0, hv⟩, rfl⟩
            have hvu : v ≤ u := by
              by_contra h
              push Not at h
              linarith [hanti h.le]
            exact hmono ⟨hv0, by linarith⟩ ⟨hu, hpos⟩ hvu
          have h1 : c * S u ≤ S (u + d) := (le_div_iff₀ hpos).1 hρ
          nlinarith
        · have hz : S (u + d) = 0 := le_antisymm (hzero ▸ hle u) (h0 _)
          rw [hz, ← hzero]
          simp
  · refine ⟨0, le_rfl, fun u hu => ?_⟩
    have hS : S u < 1 / 2 := by
      by_contra h
      push Not at h
      exact hA ⟨u, hu, h⟩
    rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (h0 _) (by linarith)

-- If the ratio `S (u + d) / S u` does not increase where `S > 0`, the same comparison holds in
-- the other direction.
private theorem crossing_bound_anti {S : ℝ → ℝ} (hanti : Antitone S) (h0 : ∀ t, 0 ≤ S t)
    {d : ℝ} (hd : 0 ≤ d) (hmono : AntitoneOn (fun s => S (s + d) / S s) {s | 0 ≤ s ∧ 0 < S s}) :
    ∃ c, 0 ≤ c ∧ ∀ u, 0 ≤ u → c * (S u * (2 * S u - 1)) ≤ S (u + d) * (2 * S u - 1) := by
  set A := {u | 0 ≤ u ∧ 1 / 2 ≤ S u}
  have hle : ∀ u, S (u + d) ≤ S u := fun u => hanti (by linarith)
  by_cases hA : A.Nonempty
  · have hbdd : BddBelow ((fun s => S (s + d) / S s) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact div_nonneg (h0 _) (h0 _)
    refine ⟨sInf ((fun s => S (s + d) / S s) '' A), ?_, fun u hu => ?_⟩
    · exact le_csInf (hA.image _) fun _ ⟨v, _, hv⟩ => hv ▸ div_nonneg (h0 _) (h0 _)
    · set c := sInf ((fun s => S (s + d) / S s) '' A)
      by_cases hS : 1 / 2 ≤ S u
      · have hpos : 0 < S u := by linarith
        have hρ : c ≤ S (u + d) / S u := csInf_le hbdd ⟨u, ⟨hu, hS⟩, rfl⟩
        have h1 : c * S u ≤ S (u + d) := (le_div_iff₀ hpos).1 hρ
        have hg : 0 ≤ 2 * S u - 1 := by linarith
        nlinarith
      · push Not at hS
        have hg : 2 * S u - 1 < 0 := by linarith
        rcases (h0 u).lt_or_eq with hpos | hzero
        · have hρ : S (u + d) / S u ≤ c := by
            refine le_csInf (hA.image _) ?_
            rintro _ ⟨v, ⟨hv0, hv⟩, rfl⟩
            have hvu : v ≤ u := by
              by_contra h
              push Not at h
              linarith [hanti h.le]
            exact hmono ⟨hv0, by linarith⟩ ⟨hu, hpos⟩ hvu
          have h1 : S (u + d) ≤ c * S u := (div_le_iff₀ hpos).1 hρ
          nlinarith
        · have hz : S (u + d) = 0 := le_antisymm (hzero ▸ hle u) (h0 _)
          rw [hz, ← hzero]
          simp
  · refine ⟨1, zero_le_one, fun u hu => ?_⟩
    have hS : S u < 1 / 2 := by
      by_contra h
      push Not at h
      exact hA ⟨u, hu, h⟩
    have hg : 2 * S u - 1 < 0 := by linarith
    nlinarith [hle u]

-- A failure rate that does not increase makes the law new worse than used.
private theorem nwu_of_dfr {S : ℝ → ℝ} (hanti : Antitone S) (h0 : ∀ t, 0 ≤ S t)
    (h1 : ∀ t, S t ≤ 1)
    (hdfr : ∀ u ≥ 0, MonotoneOn (fun s => S (s + u) / S s) {s | 0 ≤ s ∧ 0 < S s}) :
    ∀ s t, 0 ≤ s → 0 ≤ t → S s * S t ≤ S (s + t) := by
  intro s t hs ht
  rcases (h0 t).lt_or_eq with hpos | hzero
  · have hpos0 : 0 < S 0 := lt_of_lt_of_le hpos (hanti ht)
    have h := hdfr s hs ⟨le_rfl, hpos0⟩ ⟨ht, hpos⟩ ht
    simp only [zero_add] at h
    rw [div_le_div_iff₀ hpos0 hpos] at h
    rw [add_comm s t]
    nlinarith [h1 0, h0 (t + s)]
  · rw [← hzero, mul_zero]
    exact h0 _

-- The integral `∫ S (2 S - 1)` over `(0, ∞)`: at most `0` for a new worse than used law and at
-- least `0` for a new better than used law.
private theorem integral_survival_sign {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hSi : IntegrableOn (fun t => ν.real (Ioi t)) (Ioi 0)) :
    IntegrableOn (fun u => ν.real (Ioi u) * (2 * ν.real (Ioi u) - 1)) (Ioi 0) ∧
    ((∀ s t, 0 ≤ s → 0 ≤ t → ν.real (Ioi s) * ν.real (Ioi t) ≤ ν.real (Ioi (s + t))) →
      ∫ u in Ioi 0, ν.real (Ioi u) * (2 * ν.real (Ioi u) - 1) ≤ 0) ∧
    ((∀ s t, 0 ≤ s → 0 ≤ t → ν.real (Ioi (s + t)) ≤ ν.real (Ioi s) * ν.real (Ioi t)) →
      0 ≤ ∫ u in Ioi 0, ν.real (Ioi u) * (2 * ν.real (Ioi u) - 1)) := by
  set S : ℝ → ℝ := fun t => ν.real (Ioi t) with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t => measureReal_nonneg
  have hS1 : ∀ t, S t ≤ 1 := fun t => measureReal_le_one
  have hmS : Measurable S := measurable_survival ν
  have hg : IntegrableOn (fun u => S u * (2 * S u - 1)) (Ioi 0) :=
    hSi.mono' (hmS.mul ((hmS.const_mul 2).sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS0 u)]
        exact mul_le_of_le_one_right (hS0 u) (abs_le.2 ⟨by linarith [hS0 u], by linarith [hS1 u]⟩))
  have h2 : IntegrableOn (fun u => S (2 * u)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff S 0 two_pos).2 (by simpa using hSi)
  have hc : ∫ u in Ioi 0, S (2 * u) = (1 / 2) * ∫ u in Ioi 0, S u := by
    rw [integral_comp_mul_left_Ioi S 0 two_pos, mul_zero, smul_eq_mul]
    norm_num
  have hlin : ∫ u in Ioi 0, (2 * S (2 * u) - S u) = 0 := by
    rw [integral_sub (h2.const_mul 2) hSi, integral_const_mul, hc]
    ring
  refine ⟨hg, fun hnwu => ?_, fun hnbu => ?_⟩
  · refine (setIntegral_mono_on hg ((h2.const_mul 2).sub hSi) measurableSet_Ioi
      fun u hu => ?_).trans_eq hlin
    have := hnwu u u (le_of_lt hu) (le_of_lt hu)
    rw [show u + u = 2 * u by ring] at this
    change S u * (2 * S u - 1) ≤ 2 * S (2 * u) - S u
    nlinarith
  · refine hlin.symm.trans_le (setIntegral_mono_on ((h2.const_mul 2).sub hSi) hg
      measurableSet_Ioi fun u hu => ?_)
    have := hnbu u u (le_of_lt hu) (le_of_lt hu)
    rw [show u + u = 2 * u by ring] at this
    change 2 * S (2 * u) - S u ≤ S u * (2 * S u - 1)
    nlinarith

/-- **For two independent copies of nonnegative integrable times with the law $\nu$, the second
started after a delay $d \ge 0$: if the failure rate does not increase, the two copies use on
average at most the work $E\,T$ of one attempt; if it does not decrease and $T > 0$ almost surely,
they use at least that work.** Let $\nu$ be a law on the real line, the law of the time $T$ that one
attempt at a task needs (a time or a number of tokens), with survival function
$S(t) = \nu((t, \infty)) = P(T > t)$. Let $T_1, T_2$ be independent measurable random variables on a
probability space, each with the law $\nu$: the times of two copies of the task. The first copy
starts at time $0$, and the second at the delay $d$, if the first has not ended by then. The answer
comes at the first end $N = \min(T_1, d + T_2)$; both copies are then stopped at no cost, so that
they use together the work $W = N + \max(N - d, 0)$, where $\max(N - d, 0)$ is the work of the
second copy. Assume that $T \ge 0$ almost surely, that $E\,T$ is finite and that $d \ge 0$. The
failure rate *does not increase* when, for every $u \ge 0$, the ratio
$S(s + u)/S(s) = P(T > s + u \mid T > s)$ does not decrease in $s$ on the points $s \ge 0$ with
$S(s) > 0$: the longer the first copy has run, the less likely it is to end soon. The failure rate
*does not decrease* when these ratios do not increase in $s$. No density is needed.

1. If the failure rate does not increase, then $E\,W \le E\,T$.
2. If $T > 0$ almost surely and the failure rate does not decrease, then $E\,W \ge E\,T$.

Both conditions hold for the exponential laws, where $E\,W = E\,T$. No claim is made that one of the
two conditions holds for a given law.

Source: derived here. -/
theorem second_copy_and_failure_rate {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    {T₁ T₂ : Ω → ℝ} (h₁ : Measurable T₁) (h₂ : Measurable T₂) (hl₁ : HasLaw T₁ ν P)
    (hl₂ : HasLaw T₂ ν P) (hind : IndepFun T₁ T₂ P) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hint : Integrable (fun x => x) ν) {d : ℝ} (hd : 0 ≤ d) :
    ((∀ u ≥ 0, MonotoneOn (fun s => ν.real (Ioi (s + u)) / ν.real (Ioi s))
        {s | 0 ≤ s ∧ 0 < ν.real (Ioi s)}) →
      ∫ ω, copyWork d T₁ T₂ ω ∂P ≤ ∫ x, x ∂ν) ∧
    ((∀ᵐ x ∂ν, 0 < x) →
      (∀ u ≥ 0, AntitoneOn (fun s => ν.real (Ioi (s + u)) / ν.real (Ioi s))
        {s | 0 ≤ s ∧ 0 < ν.real (Ioi s)}) →
      ∫ x, x ∂ν ≤ ∫ ω, copyWork d T₁ T₂ ω ∂P) := by
  have : IsProbabilityMeasure ν := hl₁.isProbabilityMeasure_iff.1 ‹_›
  obtain ⟨-, hEW⟩ := work_with_second_copy h₁ h₂ hl₁ hl₂ hind hν hint hd
  obtain ⟨hSi, -⟩ := survival_integral hν hint
  obtain ⟨hgi, hneg, hposi⟩ := integral_survival_sign hSi
  set S : ℝ → ℝ := fun t => ν.real (Ioi t) with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t => measureReal_nonneg
  have hS1 : ∀ t, S t ≤ 1 := fun t => measureReal_le_one
  have hanti : Antitone S := fun _ _ hst => measureReal_mono (Ioi_subset_Ioi hst)
  have hmS : Measurable S := measurable_survival ν
  -- The extra work, written over `(0, ∞)`.
  have hshift : ∫ t in Ioi d, S t * (2 * S (t - d) - 1) =
      ∫ u in Ioi 0, S (u + d) * (2 * S u - 1) := by
    rw [← setIntegral_Ioi_comp_add (fun t => S t * (2 * S (t - d) - 1)) d]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      simp only [add_sub_cancel_right]
  have hsh : IntegrableOn (fun u => S (u + d) * (2 * S u - 1)) (Ioi 0) :=
    hSi.mono' ((hmS.comp (measurable_id.add measurable_const)).mul
      ((hmS.const_mul 2).sub measurable_const)).aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hS0 _)]
        calc S (u + d) * |2 * S u - 1| ≤ S (u + d) * 1 :=
              mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hS0 u], by linarith [hS1 u]⟩)
                (hS0 _)
          _ ≤ S u := by rw [mul_one]; exact hanti (by linarith))
  constructor
  · intro hdfr
    obtain ⟨c, hc0, hc⟩ := crossing_bound_mono hanti hS0 hd (hdfr d hd)
    have hnwu := nwu_of_dfr hanti hS0 hS1 hdfr
    have hle : ∫ u in Ioi 0, S (u + d) * (2 * S u - 1) ≤
        c * ∫ u in Ioi 0, S u * (2 * S u - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hsh (hgi.const_mul c) measurableSet_Ioi fun u hu =>
        hc u (le_of_lt hu)
    have := mul_nonpos_of_nonneg_of_nonpos hc0 (hneg hnwu)
    rw [hEW]
    change ∫ x, x ∂ν + ∫ t in Ioi d, S t * (2 * S (t - d) - 1) ≤ ∫ x, x ∂ν
    rw [hshift]
    linarith
  · intro hpos hifr
    obtain ⟨c, hc0, hc⟩ := crossing_bound_anti hanti hS0 hd (hifr d hd)
    have hnbu : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) ≤ S s * S t := fun s t hs ht =>
      increasingFailureRate_implies_newBetterThanUsed ν id measurable_id hpos hifr s hs t ht
    have hle : c * ∫ u in Ioi 0, S u * (2 * S u - 1) ≤
        ∫ u in Ioi 0, S (u + d) * (2 * S u - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hgi.const_mul c) hsh measurableSet_Ioi fun u hu =>
        hc u (le_of_lt hu)
    have := mul_nonneg hc0 (hposi hnbu)
    rw [hEW]
    change ∫ x, x ∂ν ≤ ∫ x, x ∂ν + ∫ t in Ioi d, S t * (2 * S (t - d) - 1)
    rw [hshift]
    linarith

/-- **For two independent copies with the exponential law of rate $r > 0$, the second started after
the delay $d \ge 0$, the two copies use on average the work $1/r$ of one attempt, and the answer
comes after $(1 - e^{-r d}/2)/r$ on average.** Let $r > 0$ and $d \ge 0$, and let $T_1, T_2$ be
independent measurable random variables on a probability space, each with the exponential law of
rate $r$, of mean $E\,T = 1/r$. Let $N = \min(T_1, d + T_2)$ and $W = N + \max(N - d, 0)$.

1. $E\,W = E\,T$.
2. $E\,T = 1/r$.
3. $E\,N = (1 - e^{-r d}/2)/r$.

So the second copy saves the time $e^{-r d}/(2 r)$ on average and costs no work; for $d = 0$ the
answer comes after $1/(2 r)$.

Source: derived here. -/
theorem exponential_second_copy {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r)
    {T₁ T₂ : Ω → ℝ} (h₁ : Measurable T₁) (h₂ : Measurable T₂)
    (hl₁ : HasLaw T₁ (expMeasure r) P) (hl₂ : HasLaw T₂ (expMeasure r) P)
    (hind : IndepFun T₁ T₂ P) {d : ℝ} (hd : 0 ≤ d) :
    ∫ ω, copyWork d T₁ T₂ ω ∂P = ∫ x, x ∂(expMeasure r) ∧
    ∫ x, x ∂(expMeasure r) = r⁻¹ ∧
    ∫ ω, answerTime d T₁ T₂ ω ∂P = (1 - Real.exp (-(r * d)) / 2) / r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hS : ∀ t, 0 ≤ t → (expMeasure r).real (Ioi t) = Real.exp (-(r * t)) := fun t ht =>
    expMeasure_real_Ioi_of_nonneg hr ht
  have hpos : ∀ᵐ x ∂(expMeasure r), 0 < x := by
    have h1 : (expMeasure r) (Ioi 0) = 1 := by
      have := hS 0 le_rfl
      rw [mul_zero, neg_zero, Real.exp_zero, measureReal_def, ENNReal.toReal_eq_one_iff] at this
      exact this
    have h0 : (expMeasure r) (Ioi 0)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_Ioi).2 h1
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_ofPred_eq, not_lt] at hx
    simp only [mem_compl_iff, mem_Ioi, not_lt]
    exact hx
  have hν : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
    filter_upwards [hpos] with x hx
    exact le_of_lt hx
  have hint : Integrable (fun x => x) (expMeasure r) := integrable_id_expMeasure hr
  -- The ratio `S (s + u) / S s` does not depend on `s ≥ 0`.
  have hratio : ∀ u ≥ 0, ∀ s ∈ {s | 0 ≤ s ∧ 0 < (expMeasure r).real (Ioi s)},
      (expMeasure r).real (Ioi (s + u)) / (expMeasure r).real (Ioi s) = Real.exp (-(r * u)) := by
    intro u hu s hs
    rw [hS _ (add_nonneg hs.1 hu), hS _ hs.1, div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
    congr 1
    ring
  have hdfr : ∀ u ≥ 0, MonotoneOn (fun s => (expMeasure r).real (Ioi (s + u)) /
      (expMeasure r).real (Ioi s)) {s | 0 ≤ s ∧ 0 < (expMeasure r).real (Ioi s)} :=
    fun u hu a ha b hb _ => by simp only [hratio u hu a ha, hratio u hu b hb, le_refl]
  have hifr : ∀ u ≥ 0, AntitoneOn (fun s => (expMeasure r).real (Ioi (s + u)) /
      (expMeasure r).real (Ioi s)) {s | 0 ≤ s ∧ 0 < (expMeasure r).real (Ioi s)} :=
    fun u hu a ha b hb _ => by simp only [hratio u hu a ha, hratio u hu b hb, le_refl]
  obtain ⟨hle, hge⟩ := second_copy_and_failure_rate h₁ h₂ hl₁ hl₂ hind hν hint hd
  have hET := integral_id_expMeasure hr
  refine ⟨le_antisymm (hle hdfr) (hge hpos hifr), hET, ?_⟩
  obtain ⟨-, -, -, h⟩ := time_with_second_copy h₁ h₂ hl₁ hl₂ hind d
  obtain ⟨-, -, hEN, -, -⟩ := h hν hint hd
  have hr2 : -(2 * r) < 0 := by linarith
  have hr1 : -r < 0 := by linarith
  have hgap : ∫ t in Ioi d, (expMeasure r).real (Ioi t) * (1 - (expMeasure r).real (Ioi (t - d))) =
      ∫ t in Ioi d, (Real.exp (-r * t) - Real.exp (r * d) * Real.exp (-(2 * r) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : d < t := ht
    rw [hS t (by linarith), hS (t - d) (by linarith)]
    have e1 : Real.exp (-(r * t)) * Real.exp (-(r * (t - d))) =
        Real.exp (r * d) * Real.exp (-(2 * r) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [show -r * t = -(r * t) by ring]
    linear_combination -e1
  rw [hEN, hET, hgap, integral_sub (integrableOn_exp_mul_Ioi hr1 d)
    ((integrableOn_exp_mul_Ioi hr2 d).const_mul _), integral_const_mul, integral_exp_mul_Ioi hr1,
    integral_exp_mul_Ioi hr2]
  have e2 : Real.exp (r * d) * Real.exp (-(2 * r) * d) = Real.exp (-(r * d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (-r * d) = Real.exp (-(r * d)) := by
    congr 1
    ring
  have e4 : Real.exp (r * d) * (-Real.exp (-(2 * r) * d) / -(2 * r)) =
      Real.exp (-(r * d)) / (2 * r) := by
    rw [neg_div_neg_eq, mul_div_assoc', e2]
  rw [e3, e4, neg_div_neg_eq]
  field_simp
  ring

end MathlibExt.Probability.SecondCopyAfterADelay
