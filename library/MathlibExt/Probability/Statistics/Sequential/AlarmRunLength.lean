/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.ConfidenceSequence
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Unconditional run length of a sequential Bernoulli alarm

The infinite product law is on natural-valued paths: invalid counts are not removed from the
sample space. The likelihood ratio is the existing product that already includes observation
zero. The time is the first threshold crossing, not a conditional delay given a crossing.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace MathlibExt.Probability.Statistics

/-- **Independent Bernoulli count stream.** On natural-valued paths the coordinates have the
product law of Bernoulli counts with common success probability $\theta\in(0,1)$.

Source: Ramdas, Grünwald, Vovk and Shafer, *Game-Theoretic Statistics and Safe Anytime-Valid
Inference*, [§2.2, (4)](https://arxiv.org/pdf/2210.01948#page=5), for likelihood-ratio processes;
the product law here specializes the observation model to binary counts. -/
@[expose] public noncomputable def bernoulliCountStream (θ : Ioo (0 : ℝ) 1) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 ⟨θ, θ.2.1.le, θ.2.2.le⟩

/-- **First likelihood-ratio alarm.** For a null defect rate $\theta$, alternative $q$ and
error level $\alpha$, the alarm is the first index $n\ge0$ at which the Bernoulli likelihood
ratio from observations $0,\ldots,n$ reaches $1/\alpha$, or $\infty$ if none does.

Source: Ramdas, Grünwald, Vovk and Shafer, *Game-Theoretic Statistics and Safe Anytime-Valid
Inference*, [§2.6, after (11)](https://arxiv.org/pdf/2210.01948#page=6), for the threshold rule. -/
@[expose] public noncomputable def bernoulliAlarmTime (θ q α : ℝ) : (ℕ → ℕ) → ℕ∞ :=
  hittingAfter (bernoulliNullLR (fun i ω ↦ ω i) q θ) (Ici (1 / α)) 0

/-- **Unconditional run length of a sequential Bernoulli alarm.** Fix a null defect rate
$\theta\in(0,1)$, an alternative $q\in(0,1)$ and a level $0<\alpha<1$. Let $T$ be the first
zero-based index $n$ at which the likelihood ratio for $q$ against $\theta$, using observations
$0,\ldots,n$, reaches or exceeds $1/\alpha$; set $T=\infty$ if it never does. Under the Bernoulli
product law $P_\theta$, $T$ is a stopping time with $P_\theta(T<\infty)\le\alpha$ and
$P_\theta(T=\infty)\ge1-\alpha>0$. Its unconditional mean is infinite, and at every finite
horizon $H$, $H(1-\alpha)\le E_\theta[\min(T,H)]\le H$.

Source: Ramdas, Grünwald, Vovk and Shafer, *Game-Theoretic Statistics and Safe Anytime-Valid
Inference*, [§2.5, (8)–(10)](https://arxiv.org/pdf/2210.01948#page=6), for the probability of
crossing. The unconditional and truncated mean bounds are consequences for this alarm. -/
public theorem bernoulliAlarm_runLength (θ q : Ioo (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let P := bernoulliCountStream θ
    let τ := bernoulliAlarmTime θ q α
    IsStoppingTime (Filtration.natural (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i)
      (fun i ↦ (measurable_pi_apply i).stronglyMeasurable)) τ ∧
      P.real {ω | τ ω < ⊤} ≤ α ∧ 1 - α ≤ P.real {ω | τ ω = ⊤} ∧
      0 < P.real {ω | τ ω = ⊤} ∧ (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P) = ⊤ ∧
      ∀ H : ℕ, (∫⁻ ω, min (τ ω : ℝ≥0∞) H ∂P) ∈
        Icc ((H : ℝ≥0∞) * ENNReal.ofReal (1 - α)) H := by
  intro P τ
  let X (i : ℕ) (ω : ℕ → ℕ) := ω i
  have hX (i) : StronglyMeasurable (X i) := (measurable_pi_apply i).stronglyMeasurable
  have hprob (t : Ioo (0 : ℝ) 1) : IsProbabilityMeasure (bernoulliCountStream t) := by
    unfold bernoulliCountStream; infer_instance
  have hi (t : Ioo (0 : ℝ) 1) : iIndepFun X (bernoulliCountStream t) :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hb (t : Ioo (0 : ℝ) 1) (i : ℕ) : IsBernoulliRV (X i) (bernoulliCountStream t) t :=
    ⟨⟨t.2.1.le, t.2.2.le⟩, (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 ⟨t, t.2.1.le, t.2.2.le⟩) i).hasLaw⟩
  have hsup := (bernoulli_null_lr_eProcess q.2 hX hi hb θ).1
  have hτ : IsStoppingTime (Filtration.natural X hX) τ :=
    hsup.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  have hprobP : IsProbabilityMeasure P := hprob θ
  have hn (ω) : τ ω = ⊤ ↔ ∀ n, θ ∈ confSeqOfEProcess
      (fun (t : Ioo (0 : ℝ) 1) n w ↦ bernoulliNullLR X q t.val n w) α n ω := by
    change hittingAfter _ _ 0 ω = ⊤ ↔ _
    simp [hittingAfter_eq_top_iff, confSeqOfEProcess, X]
  have hnever : 1 - α ≤ P.real {ω | τ ω = ⊤} := by
    simpa only [hn] using bernoulli_anytime_coverage q.2 hX hi hb hα θ
  have hfinite : P.real {ω | τ ω < ⊤} ≤ α := by
    have hm : MeasurableSet {ω | τ ω = (⊤ : ℕ∞)} := hτ.measurableSet_eq_top
    have hc : {ω | τ ω < ⊤} = {ω | τ ω = (⊤ : ℕ∞)}ᶜ := by
      ext ω; change τ ω < ⊤ ↔ τ ω ≠ ⊤; exact lt_top_iff_ne_top
    rw [hc, measureReal_compl (μ := P) hm]
    simpa using sub_le_comm.mp hnever
  have htm : Measurable fun ω ↦ (τ ω : ℝ≥0∞) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable'
  have hpos := (sub_pos.2 hα.2).trans_le hnever
  refine ⟨hτ, hfinite, hnever, hpos, ?_, ?_⟩
  · apply lintegral_eq_top_of_measure_eq_top_ne_zero htm.aemeasurable
    simpa using (ENNReal.toReal_pos_iff.1 hpos).1.ne'
  · intro H; constructor
    · have hraw : (H : ℝ≥0∞) * P {ω | τ ω = ⊤} ≤ ∫⁻ ω, min (τ ω : ℝ≥0∞) H ∂P := by
        refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := P) (htm.min measurable_const) H)
        gcongr with ω; intro hω; simp [hω]
      refine le_trans ?_ hraw
      gcongr
      exact (ENNReal.ofReal_le_ofReal hnever).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _))
    · calc _ ≤ ∫⁻ _ω, (H : ℝ≥0∞) ∂P := lintegral_mono fun _ ↦ min_le_right _ _
           _ = _ := by simp

/-- **Certain alarm for the all-defect stream.** At null rate $1/2$ and alternative $3/4$, an
all-one path has likelihood ratio $(3/2)^{n+1}$ at index $n$ and alarms at a finite index for
every $0<\alpha<1$.

Source: Ramdas, Grünwald, Vovk and Shafer, *Game-Theoretic Statistics and Safe Anytime-Valid
Inference*, [§2.6, after (11)](https://arxiv.org/pdf/2210.01948#page=6), for the crossing rule;
the all-one specialization is a calculation for the Bernoulli likelihood ratio. -/
public theorem bernoulliAlarm_all_defects {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (∀ n, bernoulliNullLR (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) (3 / 4) (1 / 2) n (fun _ ↦ 1) =
      (3 / 2 : ℝ) ^ (n + 1)) ∧ bernoulliAlarmTime (1 / 2) (3 / 4) α (fun _ ↦ 1) < ⊤ := by
  have hpow (n : ℕ) : bernoulliNullLR (fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i) (3 / 4) (1 / 2) n
      (fun _ ↦ 1) = (3 / 2 : ℝ) ^ (n + 1) := by norm_num [bernoulliNullLR, bernoulliLik, div_pow]
  refine ⟨hpow, ?_⟩
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near ((one_le_div hα.1).2 hα.2.le)
    (by norm_num : (1 : ℝ) < 3 / 2)
  apply lt_of_le_of_lt (hittingAfter_le_of_mem (Nat.zero_le n) _) (WithTop.coe_lt_top n)
  change 1 / α ≤ bernoulliNullLR _ _ _ n _
  rw [hpow]; exact hn.le

end MathlibExt.Probability.Statistics
