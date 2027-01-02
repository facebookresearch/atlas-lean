/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Incidence recovery and classification from antibody measurements

The sampling model specifies one marginal per observation. Neither independence across days
nor independence within a day is required. Day indices start at zero. The estimation bin is
fixed, whereas the decision regions for classification may change from day to day.

Source: ATLAS, *Unbiased incidence recovery and optimal classification from antibody measurements*.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Domains.Biology.Diagnostics.SerologicalIncidence

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure X}

/-- For real daily incidences $f(t)$, cumulative incidence through day $T$ is
$\sum_{t=0}^T f(t)$, including day zero and day $T$. -/
def prevalence (f : ℕ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ Finset.range (T + 1), f t

/-- In a serological model the daily infection fractions $f(t)$ are nonnegative, with
$q(T)=\sum_{t=0}^T f(t)\le 1$. On the measurement space with reference measure $\mu$,
the response densities $R_k$ at lag $k$ and the positive densities $P_T$ on day $T$ are
measurable, nonnegative and integrate to one. The negative density is $R_0$. The cohort
condition is

$$
q(T)P_T(x)=\sum_{t=0}^T f(t)R_{T-t}(x).
$$

At zero prevalence any normalized positive density is allowed. -/
structure Model (μ : Measure X) where
  f : ℕ → ℝ
  R : ℕ → X → ℝ
  P : ℕ → X → ℝ
  nonneg : ∀ t, 0 ≤ f t
  bound : ∀ T, prevalence f T ≤ 1
  measurableR : ∀ k, Measurable (R k)
  measurableP : ∀ T, Measurable (P T)
  nonnegR : ∀ k x, 0 ≤ R k x
  nonnegP : ∀ T x, 0 ≤ P T x
  normalizedR : ∀ k, ∫ x, R k x ∂μ = 1
  normalizedP : ∀ T, ∫ x, P T x ∂μ = 1
  cohorts : ∀ T x, prevalence f T * P T x =
    ∑ t ∈ Finset.range (T + 1), f t * R (T - t) x

variable (m : Model μ)

/-- On day $T$, let $q$ be cumulative incidence, $P_T$ the positive density and $R_0$ the
negative density. The measurement density at $x$ is $qP_T(x)+(1-q)R_0(x)$. -/
def measurement (T : ℕ) (x : X) : ℝ :=
  prevalence m.f T * m.P T x + (1 - prevalence m.f T) * m.R 0 x

private lemma intR (k : ℕ) : Integrable (m.R k) μ :=
  Integrable.of_integral_ne_zero (by rw [m.normalizedR]; exact one_ne_zero)

private lemma intP (T : ℕ) : Integrable (m.P T) μ :=
  Integrable.of_integral_ne_zero (by rw [m.normalizedP]; exact one_ne_zero)

private lemma convolution (T : ℕ) (x : X) : measurement m T x =
    m.R 0 x + ∑ t ∈ Finset.range T, m.f t * (m.R (T - t) x - m.R 0 x) := by
  rw [measurement, m.cohorts, prevalence, Finset.sum_range_succ, Finset.sum_range_succ,
    Nat.sub_self]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

variable (D : Set X)

/-- For a fixed measurement bin $D$ and $S$ observations on day $T$, the observed frequency
at a sample outcome is the number of those readings in $D$ divided by $S$. It is zero
for an empty sample. -/
def frequency {S : ℕ} (sample : ℕ → Fin S → Ω → X) (T : ℕ) (ω : Ω) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i, (sample T i ⁻¹' D).indicator (fun _ ↦ (1 : ℝ)) ω

/-- For lag-dependent bin probabilities $r(k)$ and observed daily frequencies $y(T)$, the
unclipped incidence estimate $g(n)$ on day $n\ge 0$ is defined by

$$
g(n)=\frac{y(n+1)-r(0)}{r(1)-r(0)}-
\sum_{t=0}^{n-1} g(t)\frac{r(n+1-t)-r(0)}{r(1)-r(0)}.
$$

The sum is empty at $n=0$. Division by zero gives zero; statistical use requires
$r(1)\ne r(0)$. -/
def estimate (r y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (y (n + 1) - r 0) / (r 1 - r 0) -
    ∑ t ∈ (Finset.range n).attach, estimate r y t.val * ((r (n + 1 - t.val) - r 0) / (r 1 - r 0))
termination_by n
decreasing_by exact Finset.mem_range.mp t.property

private lemma estimate_step (r y : ℕ → ℝ) (n : ℕ) : estimate r y n =
    (y (n + 1) - r 0) / (r 1 - r 0) -
      ∑ t ∈ Finset.range n, estimate r y t * ((r (n + 1 - t) - r 0) / (r 1 - r 0)) := by
  rw [estimate]
  exact congrArg (_ - ·) (Finset.sum_attach _ (fun t ↦
    estimate r y t * ((r (n + 1 - t) - r 0) / (r 1 - r 0))))

private lemma mean_step (n : ℕ) (hd : (∫ x in D, m.R 1 x ∂μ) ≠ ∫ x in D, m.R 0 x ∂μ) :
    let r := fun k ↦ ∫ x in D, m.R k x ∂μ
    ((∫ x in D, measurement m (n + 1) x ∂μ) - r 0) / (r 1 - r 0) -
      ∑ t ∈ Finset.range n, m.f t * ((r (n + 1 - t) - r 0) / (r 1 - r 0)) = m.f n := by
  intro r
  have hi (t : ℕ) : IntegrableOn (fun x ↦ m.f t * (m.R (n + 1 - t) x - m.R 0 x)) D μ :=
    (((intR m _).sub (intR m 0)).const_mul _).integrableOn
  simp_rw [convolution]
  rw [integral_add (intR m 0).integrableOn (integrable_finsetSum _ fun t _ ↦ hi t),
    integral_finsetSum _ (fun t _ ↦ hi t)]
  simp_rw [integral_const_mul, integral_sub (intR m _).integrableOn (intR m 0).integrableOn,
    ← mul_div_assoc]
  dsimp only [r]
  rw [add_sub_cancel_left, Finset.sum_range_succ, Nat.add_sub_cancel_left,
    add_div, ← Finset.sum_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hd)]
  exact add_sub_cancel_left _ _

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {S : ℕ} (sample : ℕ → Fin S → Ω → X)

private lemma frequency_mean (hS : S ≠ 0) (hD : MeasurableSet D)
    (hm : ∀ T i, Measurable (sample T i))
    (hl : ∀ T i s, MeasurableSet s → ν.real (sample T i ⁻¹' s) = ∫ x in s, measurement m T x ∂μ)
    (T : ℕ) : MemLp (frequency D sample T) 2 ν ∧
      (∫ ω, frequency D sample T ω ∂ν) = ∫ x in D, measurement m T x ∂μ := by
  have hi (i : Fin S) := (memLp_const (μ := ν) (p := 2) (1 : ℝ)).indicator
    (hD.preimage (hm T i)).nullMeasurableSet
  refine ⟨(memLp_finsetSum Finset.univ fun i _ ↦ hi i).const_mul _, ?_⟩
  unfold frequency
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hi i).integrable (by norm_num)]
  simp only [integral_indicator_const _ (hD.preimage (hm T _)), smul_eq_mul, mul_one,
    hl T _ D hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS), one_mul]

private lemma estimate_mean (r : ℕ → ℝ) (y : ℕ → Ω → ℝ)
    (hy : ∀ T, MemLp (y T) 2 ν)
    (hf : ∀ n, ((∫ ω, y (n + 1) ω ∂ν) - r 0) / (r 1 - r 0) -
      ∑ t ∈ Finset.range n, m.f t * ((r (n + 1 - t) - r 0) / (r 1 - r 0)) = m.f n)
    (n : ℕ) : MemLp (fun ω ↦ estimate r (fun T ↦ y T ω) n) 2 ν ∧
      (∫ ω, estimate r (fun T ↦ y T ω) n ∂ν) = m.f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let a := fun t ↦ (r (n + 1 - t) - r 0) / (r 1 - r 0)
    have hb := ((hy (n + 1)).sub (memLp_const (r 0))).mul_const (r 1 - r 0)⁻¹
    have hs (t) (ht : t ∈ Finset.range n) :=
      (ih t (Finset.mem_range.mp ht)).1.mul_const (a t)
    simp only [estimate_step r _ n]
    constructor
    · simp only [div_eq_mul_inv]
      exact hb.sub (memLp_finsetSum _ hs)
    · have hib := hb.integrable (by norm_num)
      rw [integral_sub (by simpa only [Pi.sub_apply, div_eq_mul_inv] using hib)
        ((memLp_finsetSum _ hs).integrable (by norm_num)), integral_div,
        integral_sub ((hy _).integrable (by norm_num)) (integrable_const _),
        integral_finsetSum _ fun t ht ↦ (hs t ht).integrable (by norm_num)]
      simp only [integral_const, probReal_univ, one_smul, integral_mul_const]
      refine Eq.trans ?_ (hf n)
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ congrArg (· * a t) (ih t (Finset.mem_range.mp ht)).2

/-- On day $T$ the property $p$ holds almost everywhere under each of the two class laws,
with negative density $R_0$ and positive density $P_T$ relative to $\mu$. -/
def ClassAE (T : ℕ) (p : X → Prop) : Prop :=
  (∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (m.R 0 y)), p x) ∧
  (∀ᵐ x ∂μ.withDensity (fun y ↦ ENNReal.ofReal (m.P T y)), p x)

private lemma classAE_iff (T : ℕ) (p : X → Prop) : ClassAE m T p ↔
    ∀ᵐ x ∂μ, m.R 0 x ≠ 0 ∨ m.P T x ≠ 0 → p x := by
  rw [ClassAE, ae_withDensity_iff (m.measurableR 0).ennreal_ofReal,
    ae_withDensity_iff (m.measurableP T).ennreal_ofReal, ← eventually_and]
  apply eventually_congr
  filter_upwards with x
  rw [ENNReal.ofReal_ne_zero_iff, ENNReal.ofReal_ne_zero_iff,
    lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp only [m.nonnegR, m.nonnegP, true_and, ne_comm, or_imp]

/-- Measurable positive and negative regions with neither gaps nor overlaps except on sets
null under both class laws. -/
def Admissible (T : ℕ) (A B : Set X) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ ClassAE m T fun x ↦ (x ∈ A ↔ x ∉ B)

/-- On day $T$ with prevalence $q$, the positive score is $qP_T(x)$ and the negative score
is $(1-q)R_0(x)$ for the corresponding class densities $P_T$ and $R_0$. Almost surely under
each class law, $x$ must belong to the positive region when the positive score is larger
and to the negative region when the negative score is larger. Ties impose no condition. -/
def FollowsScores (T : ℕ) (A B : Set X) : Prop :=
  ClassAE m T fun x ↦
    ((1 - prevalence m.f T) * m.R 0 x < prevalence m.f T * m.P T x → x ∈ A) ∧
    (prevalence m.f T * m.P T x < (1 - prevalence m.f T) * m.R 0 x → x ∈ B)

/-- For positive and negative regions $A,B$ on day $T$ with prevalence $q$, negative density
$R_0$ and positive density $P_T$ relative to $\mu$, the weighted error is

$$
(1-q)\int_A R_0\,d\mu + q\int_B P_T\,d\mu.
$$
-/
def loss (T : ℕ) (A B : Set X) : ℝ :=
  (1 - prevalence m.f T) * (∫ x in A, m.R 0 x ∂μ) +
    prevalence m.f T * (∫ x in B, m.P T x ∂μ)

private lemma loss_bound (T : ℕ) {A B : Set X} (h : Admissible m T A B) :
    let v := ∫ x, min ((1 - prevalence m.f T) * m.R 0 x) (prevalence m.f T * m.P T x) ∂μ
    v ≤ loss m T A B ∧ (v = loss m T A B ↔ FollowsScores m T A B) := by
  simp only [Admissible, FollowsScores, classAE_iff] at h ⊢
  let a := fun x ↦ (1 - prevalence m.f T) * m.R 0 x
  let b := fun x ↦ prevalence m.f T * m.P T x
  let c := fun x ↦ A.indicator a x + B.indicator b x
  have ha : Integrable a μ := (intR m 0).const_mul _
  have hb : Integrable b μ := (intP m T).const_mul _
  have hc : Integrable c μ := (ha.indicator h.1).add (hb.indicator h.2.1)
  have he : loss m T A B = ∫ x, c x ∂μ := by
    unfold c
    rw [integral_add (ha.indicator h.1) (hb.indicator h.2.1), integral_indicator h.1,
      integral_indicator h.2.1, integral_const_mul, integral_const_mul]
    rfl
  have hp : ∀ᵐ x ∂μ, min (a x) (b x) ≤ c x ∧
      (min (a x) (b x) = c x ↔ (m.R 0 x ≠ 0 ∨ m.P T x ≠ 0 →
        (a x < b x → x ∈ A) ∧ (b x < a x → x ∈ B))) := by
    filter_upwards [h.2.2] with x hx
    by_cases hs : m.R 0 x ≠ 0 ∨ m.P T x ≠ 0
    · specialize hx hs
      by_cases hA : x ∈ A
      · simp [c, hA, hx.mp hA, hs]
      · have hB : x ∈ B := by by_contra hn; exact hA (hx.mpr hn)
        simp [c, hA, hB, hs]
    · push Not at hs
      simp [c, indicator, a, b, hs.1, hs.2]
  have hmin : Integrable (fun x ↦ min (a x) (b x)) μ := ha.inf hb
  have hle : (fun x ↦ min (a x) (b x)) ≤ᵐ[μ] c := hp.mono fun _ hx ↦ hx.1
  rw [he]
  refine ⟨integral_mono_ae hmin hc hle, (integral_eq_iff_of_ae_le hmin hc hle).trans ?_⟩
  exact eventually_congr (hp.mono fun _ hx ↦ hx.2)

private lemma strict_cells (T : ℕ) :
    let a := fun x ↦ (1 - prevalence m.f T) * m.R 0 x
    let b := fun x ↦ prevalence m.f T * m.P T x
    let A := {x | a x < b x}
    let B := {x | b x < a x}
    Admissible m T A Aᶜ ∧ FollowsScores m T A Aᶜ ∧
      (ClassAE m T (fun x ↦ a x ≠ b x) →
        Admissible m T A B ∧ FollowsScores m T A B ∧
        ∀ U V, Admissible m T U V → loss m T U V = loss m T A B →
          ClassAE m T fun x ↦ (x ∈ U ↔ x ∈ A) ∧ (x ∈ V ↔ x ∈ B)) := by
  intro a b A B
  have ha : Measurable a := measurable_const.mul (m.measurableR 0)
  have hb : Measurable b := measurable_const.mul (m.measurableP T)
  have hA : MeasurableSet A := measurableSet_lt ha hb
  refine ⟨⟨hA, hA.compl, (classAE_iff m T _).mpr (ae_of_all _ fun x _ ↦ by simp)⟩,
    (classAE_iff m T _).mpr (ae_of_all _ fun x _ ↦ ⟨id, fun h ↦ not_lt_of_ge h.le⟩),
    fun ht ↦ ?_⟩
  rw [classAE_iff] at ht
  have hab : Admissible m T A B := by
    refine ⟨hA, measurableSet_lt hb ha, (classAE_iff m T _).mpr ?_⟩
    filter_upwards [ht] with x hx hs
    change a x < b x ↔ ¬ b x < a x
    exact ⟨fun h ↦ not_lt_of_ge h.le, fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hx hs)⟩
  have hw : FollowsScores m T A B := (classAE_iff m T _).mpr (ae_of_all _ fun _ _ ↦ ⟨id, id⟩)
  refine ⟨hab, hw, fun U V huv he ↦ (classAE_iff m T _).mpr ?_⟩
  have hu := (loss_bound m T huv).2.mp (((loss_bound m T hab).2.mpr hw).trans he.symm)
  simp only [Admissible, FollowsScores, classAE_iff] at huv hu
  filter_upwards [ht, huv.2.2, hu] with x hx hp hs h
  specialize hp h
  specialize hs h
  rcases lt_or_gt_of_ne (hx h) with hlt | hgt
  · have hU := hs.1 hlt
    exact ⟨iff_of_true hU hlt, iff_of_false (hp.mp hU) (not_lt.mpr hlt.le)⟩
  · have hV := hs.2 hgt
    exact ⟨iff_of_false (fun hU ↦ hp.mp hU hV) (not_lt.mpr hgt.le), iff_of_true hV hgt⟩

/-- The day-`T` measurement density has the incidence convolution below. For any fixed
measurable bin distinguishing lag one from lag zero and any positive number of samples per
day with the stated marginal densities, the bin frequency, incidence estimate and cumulative
estimate have the respective population means. Incidence and cumulative estimates through
`T` use observations through `T + 1`; their mean squared errors equal their variances.
Independently of the estimation bin, minimum daily loss is the integral of the smaller
weighted density. Among admissible pairs it is attained exactly by assigning strict winners
to their classes, with arbitrary measurable tie assignments. With ties null under both
classes the strict regions are admissible and uniquely optimal up to both null sets.
Daily optima also minimize every finite sum of daily losses. This optimality is for true
prevalence, not a claim of optimality for a plug-in estimate. -/
theorem unbiasedIncidence_and_optimalClassification :
    (∀ T x, measurement m T x = m.R 0 x +
      ∑ t ∈ Finset.range T, m.f t * (m.R (T - t) x - m.R 0 x)) ∧
    (∀ D : Set X, MeasurableSet D → (∫ x in D, m.R 1 x ∂μ) ≠ (∫ x in D, m.R 0 x ∂μ) →
      S ≠ 0 → (∀ T i, Measurable (sample T i)) →
      (∀ T i s, MeasurableSet s → ν.real (sample T i ⁻¹' s) = ∫ x in s, measurement m T x ∂μ) →
      ∀ T, let r := fun k ↦ ∫ x in D, m.R k x ∂μ
           let g := fun ω ↦ estimate r (fun t ↦ frequency D sample t ω)
           let q := fun ω ↦ prevalence (g ω) T
           (∫ ω, frequency D sample T ω ∂ν) = (∫ x in D, measurement m T x ∂μ) ∧
           (∫ ω, g ω T ∂ν) = m.f T ∧ (∫ ω, q ω ∂ν) = prevalence m.f T ∧
           MemLp (fun ω ↦ g ω T) 2 ν ∧ MemLp q 2 ν ∧
           (∫ ω, (g ω T - m.f T) ^ 2 ∂ν) = variance (fun ω ↦ g ω T) ν ∧
           (∫ ω, (q ω - prevalence m.f T) ^ 2 ∂ν) = variance q ν) ∧
    (∀ T, let a := fun x ↦ (1 - prevalence m.f T) * m.R 0 x
           let b := fun x ↦ prevalence m.f T * m.P T x
           let A := {x | a x < b x}
           let B := {x | b x < a x}
           let v := ∫ x, min (a x) (b x) ∂μ
           (∀ U V, Admissible m T U V →
             v ≤ loss m T U V ∧ (v = loss m T U V ↔ FollowsScores m T U V)) ∧
           Admissible m T A Aᶜ ∧ FollowsScores m T A Aᶜ ∧
           (ClassAE m T (fun x ↦ a x ≠ b x) →
             Admissible m T A B ∧ FollowsScores m T A B ∧
             ∀ U V, Admissible m T U V → loss m T U V = loss m T A B →
               ClassAE m T fun x ↦ (x ∈ U ↔ x ∈ A) ∧ (x ∈ V ↔ x ∈ B))) ∧
    ∀ (days : Finset ℕ) (A B U V : ℕ → Set X),
      (∀ T ∈ days, Admissible m T (A T) (B T) ∧ FollowsScores m T (A T) (B T) ∧
        Admissible m T (U T) (V T)) →
      ∑ T ∈ days, loss m T (A T) (B T) ≤ ∑ T ∈ days, loss m T (U T) (V T) := by
  refine ⟨convolution m, ?_, fun T ↦ ⟨fun _ _ ↦ loss_bound m T, strict_cells m T⟩, ?_⟩
  · intro D hD hd hS hm hl T r g q
    have hy := frequency_mean m D sample hS hD hm hl
    have hg := estimate_mean m r (frequency D sample) (fun t ↦ (hy t).1) (by
      intro n
      rw [(hy (n + 1)).2]
      exact mean_step m D n hd)
    have hq : MemLp q 2 ν := memLp_finsetSum _ fun t _ ↦ (hg t).1
    have hmean : (∫ ω, q ω ∂ν) = prevalence m.f T := by
      unfold q prevalence
      rw [integral_finsetSum _ fun t _ ↦ (hg t).1.integrable (by norm_num)]
      exact Finset.sum_congr rfl fun t _ ↦ (hg t).2
    refine ⟨(hy T).2, (hg T).2, hmean, (hg T).1, hq, ?_, ?_⟩
    · rw [variance_eq_integral (hg T).1.aemeasurable, (hg T).2]
    · rw [variance_eq_integral hq.aemeasurable, hmean]
  · intro days A B U V h
    apply Finset.sum_le_sum
    intro T hT
    obtain ⟨hab, hw, huv⟩ := h T hT
    exact ((loss_bound m T hab).2.mpr hw).symm.trans_le (loss_bound m T huv).1

end Domains.Biology.Diagnostics.SerologicalIncidence
