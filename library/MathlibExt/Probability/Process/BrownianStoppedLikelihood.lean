/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.ConditionalExpectation
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import MathlibExt.Probability.Process.Girsanov
import MathlibExt.Probability.BrownianHittingTime
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Tactic

/-! # Comparing Brownian drifts at a stopping time

Changing the drift at a fixed terminal date defines two probability measures. On the smaller
σ-algebra at a bounded stopping time, both likelihoods stop at the observed time. The ratio
therefore depends on the stopped position and the elapsed time, not on the terminal position.

At the first hit of the line $a+bt$, the likelihood for drift $2b$ is exactly $e^{2ab}$.
On paths not yet hitting, a half-exponent bound makes the residual expectation vanish.
-/

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Brownian likelihood for a constant drift.** For drift $c$, the likelihood at time $t$
relative to zero drift is $Z_c(t)=\exp(c B_t-c^2t/2)$.

Source: S. Lalley, *The Cameron–Martin Formula and Barrier Options*,
[§2.1, equation (1), p. 1](https://www.stat.uchicago.edu/~lalley/Courses/390/Lecture8.pdf#page=1). -/
@[expose] public noncomputable def brownianLikelihood (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ := exp (c * B t ω - c ^ 2 * t / 2)

namespace StoppedDrift

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

private abbrev F (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) :=
  Filtration.natural B fun t ↦ (hm t).stronglyMeasurable

private lemma normalized {X : Ω → ℝ} {t : ℝ≥0} (hX : HasLaw X (gaussianReal 0 t) P) (c : ℝ) :
    Integrable (fun ω ↦ exp (c * X ω - c ^ 2 * t / 2)) P ∧
      (∫ ω, exp (c * X ω - c ^ 2 * t / 2) ∂P) = 1 := by
  have hg := hX.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := t) c)
  simp_rw [Real.exp_sub]
  refine ⟨hg.div_const _, ?_⟩
  rw [integral_div]; change mgf X P c / _ = 1
  rw [mgf_gaussianReal hX]
  simp [mul_comm (t : ℝ) (c ^ 2)]

/-- **Brownian exponential martingale.** Let $B$ be standard Brownian motion under $P$ with
measurable coordinates. For each real drift $c$, the likelihood $Z_c(t)=\exp(cB_t-c^2t/2)$
is positive everywhere, has expectation one, and is a martingale in the raw natural filtration
of $B$.

Source: S. Lalley, *The Cameron–Martin Formula and Barrier Options*,
[§2.1, Proposition 1, pp. 1–2](https://www.stat.uchicago.edu/~lalley/Courses/390/Lecture8.pdf#page=1). -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.likelihood_martingale
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (c : ℝ) :
    Martingale (brownianLikelihood B c)
      (Filtration.natural B (fun t ↦ (hm t).stronglyMeasurable)) P ∧
      ∀ t, (∀ ω, 0 < brownianLikelihood B c t ω) ∧ (∫ ω, brownianLikelihood B c t ω ∂P) = 1 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ha (t) : StronglyMeasurable[F B hm t] (brownianLikelihood B c t) :=
    ((measurable_const.mul ((Filtration.stronglyAdapted_natural
      (fun i ↦ (hm i).stronglyMeasurable) t).measurable)).sub
      measurable_const).exp.stronglyMeasurable
  refine ⟨⟨ha, fun {s t} hst ↦ ?_⟩, fun t ↦ ⟨fun _ ↦ exp_pos _, (normalized (hB.hasLaw_eval t) c).2⟩⟩
  let D := fun ω ↦ B t ω - B s ω
  let G (ω : Ω) := exp (c * D ω - c ^ 2 * ((t : ℝ) - s) / 2)
  have hl : HasLaw D (gaussianReal 0 (t - s)) P := by
    have h := hB.hasLaw_sub t s
    have hv : nnDist t.val s.val = t - s := by
      apply NNReal.eq
      rw [coe_nnDist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show s.val ≤ t.val from hst)),
        NNReal.coe_sub hst]; rfl
    rwa [hv] at h
  have hg : Integrable G P ∧ (∫ ω, G ω ∂P) = 1 := by
    simpa only [NNReal.coe_sub hst, G] using normalized hl c
  have he : brownianLikelihood B c t = brownianLikelihood B c s * G := by
    funext ω; dsimp [G, D, brownianLikelihood]; rw [← Real.exp_add]; congr 1; ring
  have hi := (hB.indep_natural hm s t hst)
  have hgm : StronglyMeasurable[MeasurableSpace.comap D inferInstance] G :=
    ((measurable_const.mul (comap_measurable D)).sub measurable_const).exp.stronglyMeasurable
  have hc := condExp_indep_eq ((hm t).sub (hm s)).comap_le ((F B hm).le s) hgm hi
  rw [hg.2] at hc
  rw [he]; refine (condExp_mul_of_stronglyMeasurable_left (ha s)
    (he ▸ (normalized (hB.hasLaw_eval t) c).1) hg.1).trans ?_
  filter_upwards [hc] with ω hω; simp only [Pi.mul_apply, hω, mul_one]

private lemma trim_likelihood (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (c : ℝ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (F B hm) τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    let Z := brownianLikelihood B c
    (P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω))).trim hτ.measurableSpace_le =
      (P.trim hτ.measurableSpace_le).withDensity (fun ω ↦ ENNReal.ofReal (stoppedValue Z τ ω)) := by
  intro Z
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hZ := (hB.likelihood_martingale hm c).1
  have hct (ω : Ω) : Continuous (fun t ↦ Z t ω) := by dsimp [Z, brownianLikelihood]; fun_prop
  have hops := stoppedValue_ae_eq_condExp_of_le_of_continuous hZ hct hτ
    (isStoppingTime_const _ T) hb (fun _ ↦ le_rfl)
  rw [stoppedValue_const] at hops
  have hsm := measurable_stoppedValue
    (hZ.stronglyAdapted.isStronglyProgressive_of_continuous hct) hτ
  have hi := hZ.integrable T
  have his : Integrable (stoppedValue Z τ) P := integrable_condExp.congr hops.symm
  refine @Measure.ext _ hτ.measurableSpace _ _ (fun s hs ↦ ?_)
  rw [trim_measurableSet_eq _ hs, withDensity_apply _ (hτ.measurableSpace_le _ hs),
    @withDensity_apply _ hτ.measurableSpace _ _ _ hs,
    setLIntegral_trim _ hsm.ennreal_ofReal hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun _ ↦ (exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal his.integrableOn (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  congr 1; rw [← setIntegral_condExp hτ.measurableSpace_le hi hs]
  exact integral_congr_ae (ae_restrict_of_ae hops.symm)

/-- **Brownian likelihood ratio at a bounded stopping time.** Let $B$ be standard Brownian motion
under $P$, with measurable coordinates and continuous paths for every sample. Let $\tau$ be a
stopping time for the raw natural filtration of $B$, with $\tau(\omega)\le T$ for every sample
and a fixed finite $T$. For $c\in\mathbb R$, tilt $P$ by $\exp(cB_T-c^2T/2)$ and restrict the
result to the raw stopped σ-algebra $\mathcal F_\tau$ to obtain $Q_c$. For real $a,b$, both $Q_a$
and $Q_b$ are probability measures. The density of $Q_b$ with respect to $Q_a$ is
$\exp((b-a)B_\tau-(b^2-a^2)\tau/2)$, $Q_a$-almost everywhere.

Source: S. Lalley, *The Cameron–Martin Formula and Barrier Options*,
[§2.5, Corollary 2, equations (13)–(14), p. 6](https://www.stat.uchicago.edu/~lalley/Courses/390/Lecture8.pdf#page=6). -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.stopped_drift_likelihood
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.natural B fun t ↦ (hm t).stronglyMeasurable) τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) (a b : ℝ) :
    let Q (c : ℝ) := (P.withDensity (fun ω ↦ ENNReal.ofReal (brownianLikelihood B c T ω))).trim
      hτ.measurableSpace_le
    let R (ω : Ω) := ENNReal.ofReal (exp ((b - a) * stoppedValue B τ ω -
      (b ^ 2 - a ^ 2) * ((τ ω).untopA : ℝ≥0) / 2))
    IsProbabilityMeasure (Q a) ∧ IsProbabilityMeasure (Q b) ∧ Q b = (Q a).withDensity R ∧
      (Q b).rnDeriv (Q a) =ᵐ[Q a] R := by
  intro Q R
  have : IsProbabilityMeasure P := (hB.hasLaw_eval T).isProbabilityMeasure
  let L (c : ℝ) (ω : Ω) := ENNReal.ofReal (stoppedValue (brownianLikelihood B c) τ ω)
  have hL (c : ℝ) : Measurable[hτ.measurableSpace] (L c) := by
    have hZ := (hB.likelihood_martingale hm c).1
    exact (measurable_stoppedValue (hZ.stronglyAdapted.isStronglyProgressive_of_continuous
      (fun ω ↦ by dsimp [brownianLikelihood]; fun_prop)) hτ).ennreal_ofReal
  have hR : Measurable[hτ.measurableSpace] R := by
    have hmB := measurable_stoppedValue ((Filtration.stronglyAdapted_natural
      (fun i ↦ (hm i).stronglyMeasurable)).isStronglyProgressive_of_continuous hc) hτ
    apply Measurable.ennreal_ofReal
    exact (((measurable_const.mul hmB).sub ((measurable_const.mul
      (NNReal.continuous_coe.measurable.comp hτ.measurable.untopA)).div_const 2)).exp)
  have hprob (c : ℝ) : IsProbabilityMeasure (Q c) := by
    have law := MathlibExt.Probability.GirsanovWanted.IsBrownianReal.hasLaw_sub_drift_withDensity
      hB c T {T} (by simp)
    have hp : IsProbabilityMeasure
        (P.withDensity fun ω ↦ ENNReal.ofReal (brownianLikelihood B c T ω)) := by
      simpa only [brownianLikelihood] using law.isProbabilityMeasure
    constructor
    rw [trim_measurableSet_eq _ MeasurableSet.univ]
    exact measure_univ
  have hmul : L b = L a * R := by
    funext ω; change ENNReal.ofReal (exp _) = ENNReal.ofReal (exp _) * ENNReal.ofReal (exp _)
    rw [← ENNReal.ofReal_mul (exp_nonneg _), ← Real.exp_add]; congr 2; dsimp [stoppedValue]; ring
  have he : Q b = (Q a).withDensity R := by
    rw [show Q b = (P.trim hτ.measurableSpace_le).withDensity (L b) from
        trim_likelihood hB hm hc b hτ hb,
      hmul, @withDensity_mul _ hτ.measurableSpace _ _ _ (hL a) hR,
      ← show Q a = (P.trim hτ.measurableSpace_le).withDensity (L a) from
        trim_likelihood hB hm hc a hτ hb]
  have := hprob a
  refine ⟨hprob a, hprob b, he, ?_⟩
  rw [he]; exact @Measure.rnDeriv_withDensity _ hτ.measurableSpace (Q a) _ R hR

private def hit (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) := {ω | ∃ t ≤ T, X t ω = a}

omit m in
private lemma at_hit {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ} {T : ℝ≥0}
    (hc : Continuous (X · ω)) (h : ω ∈ hit X a T) : X (hittingBtwn X {a} 0 T ω) ω = a := by
  obtain ⟨t, ht, he⟩ := h
  have hex : ∃ j ∈ Icc 0 T, X j ω ∈ ({a} : Set ℝ) := ⟨t, ⟨zero_le, ht⟩, he⟩
  simp only [hittingBtwn_def, ite_eq_left hex]
  exact ((isClosed_Icc.inter (isClosed_singleton.preimage hc)).csInf_mem
    ⟨t, ⟨zero_le, ht⟩, he⟩ (OrderBot.bddBelow _)).2

private lemma stop_hit {X : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 m}
    (hm : Adapted ℱ X) (hc : ∀ ω, Continuous (X · ω)) (a : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ ((hittingBtwn X {a} 0 T ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : T ≤ t
  · convert MeasurableSet.univ (m := ℱ t) using 1
    ext ω; simp only [mem_univ, iff_true]
    exact WithTop.coe_le_coe.mpr ((hittingBtwn_le ω).trans ht)
  · have hlt := lt_of_not_ge ht
    convert @measurableSet_exists_le_eq_of_continuous Ω X (ℱ t) a t
      (fun u hu ↦ (hm u).mono (ℱ.mono hu) le_rfl) hc using 1
    ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    constructor
    · intro hu
      by_cases he : ω ∈ hit X a T
      · exact ⟨_, hu, at_hit (hc ω) he⟩
      · have hn : ¬ ∃ j ∈ Icc 0 T, X j ω ∈ ({a} : Set ℝ) :=
          fun ⟨j, hj, hv⟩ ↦ he ⟨j, hj.2, hv⟩
        simp only [hittingBtwn_def, ite_eq_right hn] at hu; exact (ht hu).elim
    · rintro ⟨j, hj, hv⟩
      exact (hittingBtwn_le_of_mem (show (0 : ℝ≥0) ≤ j from zero_le) (hj.trans hlt.le) hv).trans hj

private lemma finite_error (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (T : ℝ≥0) :
    let X (t : ℝ≥0) (ω : Ω) := B t ω - b * t
    0 ≤ 1 - P.real (hit X a T) * exp (2 * b * a) ∧
      1 - P.real (hit X a T) * exp (2 * b * a) ≤ exp (a * b - b ^ 2 * T / 2) := by
  intro X
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let H := hit X a T
  let u := hittingBtwn X {a} 0 T
  let M := brownianLikelihood B (2 * b)
  let N := brownianLikelihood B b
  let τ (ω : Ω) : WithTop ℝ≥0 := u ω
  have hx (ω) : Continuous (X · ω) := by dsimp [X]; fun_prop
  have had : Adapted (F B hm) X := fun t ↦
    ((Filtration.stronglyAdapted_natural
      (fun i ↦ (hm i).stronglyMeasurable) t).measurable).sub measurable_const
  have hH : MeasurableSet H :=
    measurableSet_exists_le_eq_of_continuous a T (fun t _ ↦ (hm t).sub measurable_const) hx
  have hs : IsStoppingTime (F B hm) τ := stop_hit had hx a T
  have hM := (hB.likelihood_martingale hm (2 * b)).1
  have hmc (ω) : Continuous (M · ω) := by dsimp [M, brownianLikelihood]; fun_prop
  have hsamp := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hmc hs (isStoppingTime_const _ T)
    (fun ω ↦ WithTop.coe_le_coe.mpr (hittingBtwn_le ω)) (fun _ ↦ le_rfl)
  rw [stoppedValue_const] at hsamp
  have his : Integrable (stoppedValue M τ) P := integrable_condExp.congr hsamp.symm
  have he : (∫ ω, stoppedValue M τ ω ∂P) = 1 := by
    rw [integral_congr_ae hsamp, integral_condExp hs.measurableSpace_le]
    exact (normalized (hB.hasLaw_eval T) _).2
  have hsplit := integral_add_compl hH his
  rw [he] at hsplit
  have hhit : (∫ ω in H, stoppedValue M τ ω ∂P) = P.real H * exp (2 * b * a) := by
    rw [← smul_eq_mul, ← setIntegral_const]; apply setIntegral_congr_fun hH
    intro ω hw; have hv := at_hit (hx ω) hw
    change B (u ω) ω - b * (u ω : ℝ) = a at hv
    change exp _ = exp _; congr 1
    change 2 * b * B (u ω) ω - (2 * b) ^ 2 * (u ω : ℝ) / 2 = _; nlinarith [hv]
  rw [hhit] at hsplit
  have hbound : ∀ᵐ ω ∂P.restrict Hᶜ, stoppedValue M τ ω ≤ exp (a * b - b ^ 2 * T / 2) * N T ω := by
    filter_upwards [ae_restrict_mem hH.compl,
      ae_restrict_of_ae hB.eval_zero_ae_eq_zero] with ω hnot h0
    have hn : ¬ ∃ j ∈ Icc 0 T, X j ω ∈ ({a} : Set ℝ) := fun ⟨j, hj, hv⟩ ↦ hnot ⟨j, hj.2, hv⟩
    have hu : u ω = T := by simp only [u, hittingBtwn_def, ite_eq_right hn]
    have hxT : X T ω < a := by
      by_contra! hge
      have hz : X 0 ω ≤ a := by simpa [X, h0] using ha.le
      obtain ⟨j, hj, hv⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ T from zero_le)
        (hx ω).continuousOn ⟨hz, hge⟩
      exact hn ⟨j, hj, hv⟩
    change B T ω - b * T < a at hxT
    change exp (2 * b * B (u ω) ω - (2 * b) ^ 2 * (u ω : ℝ) / 2) ≤ _ * exp _
    rw [hu, ← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_lt_mul_of_pos_left hxT hb]
  have hn := normalized (hB.hasLaw_eval T) b
  have hni : Integrable (fun ω ↦ exp (a * b - b ^ 2 * T / 2) * N T ω) P := hn.1.const_mul _
  have hle := (integral_mono_ae his.integrableOn hni.integrableOn hbound).trans
    (setIntegral_le_integral hni (ae_of_all _ fun _ ↦ mul_nonneg (exp_nonneg _) (exp_nonneg _)))
  rw [integral_const_mul, show (∫ ω, N T ω ∂P) = 1 from hn.2, mul_one] at hle
  have hp : 0 ≤ ∫ ω in Hᶜ, stoppedValue M τ ω ∂P := integral_nonneg (fun _ ↦ exp_nonneg _)
  change 0 ≤ 1 - P.real H * _ ∧ _; constructor <;> linarith

private lemma crossing_regular (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P.real {ω | ∃ t : ℝ≥0, B t ω = a + b * t} = exp (-(2 * b * a)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X (t : ℝ≥0) (ω : Ω) := B t ω - b * t
  let H (n : ℕ) := hit X a n
  let E := {ω | ∃ t : ℝ≥0, B t ω = a + b * t}
  have hE : ⋃ n, H n = E := by
    ext ω; simp only [mem_iUnion]; constructor
    · rintro ⟨n, t, _, he⟩; exact ⟨t, sub_eq_iff_eq_add.mp he⟩
    · rintro ⟨t, ht⟩; obtain ⟨n, hn⟩ := exists_nat_ge t; exact ⟨n, t, hn, sub_eq_iff_eq_add.mpr ht⟩
  have hmH : Monotone H := fun i j hij _ ⟨t, ht, he⟩ ↦ ⟨t, ht.trans (by exact_mod_cast hij), he⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P E)).comp
    (hE ▸ tendsto_measure_iUnion_atTop (μ := P) hmH)
  have hz : Tendsto (fun n : ℕ ↦ exp (a * b - b ^ 2 * n / 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hn := (tendsto_const_mul_atTop_of_pos (show 0 < b ^ 2 / 2 by positivity)).2
      (tendsto_natCast_atTop_atTop (R := ℝ))
    convert tendsto_atBot_add_const_left atTop (a * b) (tendsto_neg_atTop_atBot.comp hn) using 1
    funext n; dsimp; ring
  have hboth : Tendsto (fun n : ℕ ↦ 1 - P.real (H n) * exp (2 * b * a)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (finite_error hB hm hc ha hb n).1)
      (fun n ↦ (finite_error hB hm hc ha hb n).2) hz
  have hlim' : Tendsto (fun n ↦ P.real (H n)) atTop (𝓝 (P.real E)) := hlim
  have he := tendsto_nhds_unique hboth (tendsto_const_nhds.sub (hlim'.mul_const (exp (2 * b * a))))
  change P.real E = _; rw [Real.exp_neg]; field_simp; linarith

/-- **Probability that Brownian motion hits an ascending line.** For standard Brownian
motion $B$ starting at zero and $a,b>0$, the probability that $B_t=a+bt$ for some
$t\ge0$ is $\exp(-2ab)$.

Source: S. Lalley, *The Cameron–Martin Formula and Barrier Options*,
[§3, equations (15)–(18), p. 7](https://www.stat.uchicago.edu/~lalley/Courses/390/Lecture8.pdf#page=7). -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.measure_hits_line (hB : IsBrownianReal B P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P.real {ω | ∃ t : ℝ≥0, B t ω = a + b * t} = exp (-(2 * a * b)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let V (t : ℝ≥0) := (hB.aemeasurable t).mk (B t)
  have he (t) : B t =ᵐ[P] V t := (hB.aemeasurable t).ae_eq_mk
  obtain ⟨W, hm, hc, hWV, hW⟩ :=
    (hB.toIsPreBrownianReal.congr he).exists_isBrownianReal_modification
      (fun t ↦ (hB.aemeasurable t).measurable_mk)
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ t, B t ω = W t ω := by
    filter_upwards [hB.cont, ae_all_iff.2 (fun n : ℕ ↦ (he (d n)).trans (hWV (d n)).symm)]
      with ω hpath hd
    exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hpath (hc ω) (funext hd))
  have hset : {ω | ∃ t : ℝ≥0, B t ω = a + b * t} =ᵐ[P] {ω | ∃ t : ℝ≥0, W t ω = a + b * t} := by
    filter_upwards [hall] with ω h; simp only [h]
  rw [measureReal_congr hset, crossing_regular hW hm hc ha hb]; congr 2; ring

end StoppedDrift
end ProbabilityTheory
