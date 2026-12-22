/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Robustness.RandomizedSmoothing
public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Finite-sample Monte Carlo certification for randomized smoothing

This module proves the conditional binomial law and the unconditional certificate-failure
bound for two independent Gaussian sample batches.

## Main results

* `Cslib.MachineLearning.Robustness.certify_failure_probability_le`: finite-sample certification
  for a measurable classifier, positive noise scale, sample sizes `n₀, n : ℕ`, and `0 < α < 1`.

Source: J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via
randomized smoothing*, ICML 2019, PMLR 97, 1310–1320, Proposition 2 and Section 3.2,
https://proceedings.mlr.press/v97/cohen19c.html.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.ExactTests

namespace Cslib.MachineLearning.Robustness

open scoped Classical in
private theorem sample_count_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) (hs : MeasurableSet s) (n : ℕ) :
    HasLaw (fun z : Fin n → Ω => (Finset.univ.filter fun i => z i ∈ s).card)
      (binomial n ⟨μ.real s, ⟨measureReal_nonneg, measureReal_le_one⟩⟩)
      (Measure.pi fun _ : Fin n => μ) := by
  classical
  let p : unitInterval := ⟨μ.real s, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  let b : Ω → Prop := fun z => z ∈ s
  have hb : Measurable b := hs.mem
  have hmap : μ.map b = bernoulliMeasure True False p := by
    apply Measure.ext_of_measureReal_singleton
    intro t
    by_cases ht : t
    · have hpre : b ⁻¹' {t} = s := by ext z; simp [b, ht]
      rw [map_measureReal_apply hb (.of_discrete), hpre]
      simp [ht, p]
    · have hpre : b ⁻¹' {t} = sᶜ := by ext z; simp [b, ht]
      rw [map_measureReal_apply hb (.of_discrete), hpre, probReal_compl_eq_one_sub hs]
      simp [ht, p]
  have hpi : (Measure.pi fun _ : Fin n => μ).map (fun z i => b (z i)) =
      Measure.pi (fun _ : Fin n => bernoulliMeasure True False p) := by
    rw [Measure.pi_map_pi (fun _ => hb.aemeasurable)]
    simp_rw [hmap]
  have hset : HasLaw (fun z : Fin n → Ω => {i | z i ∈ s})
      (setBernoulli (Set.univ : Set (Fin n)) p) (Measure.pi fun _ : Fin n => μ) := by
    rw [setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    have hpred : HasLaw (fun z : Fin n → Ω => fun i => b (z i))
        (Measure.pi fun _ : Fin n => bernoulliMeasure True False p)
        (Measure.pi fun _ : Fin n => μ) :=
      ⟨(measurable_pi_iff.mpr (fun i => hb.comp (measurable_pi_apply i))).aemeasurable, hpi⟩
    simpa [Function.comp_def, b] using
      (hasLaw_map MeasurableEquiv.setOfPred.measurable.aemeasurable).comp hpred
  have hcard : (setBernoulli (Set.univ : Set (Fin n)) p).map Set.ncard = binomial n p := by
    apply Measure.ext_of_measureReal_singleton
    intro k
    rw [map_ncard_setBernoulli_real_singleton (Set.finite_univ) p k,
      binomial_real_singleton]
    simp
  have hcount := (hasLaw_map measurable_ncard.aemeasurable).comp hset
  rw [hcard] at hcount
  simpa [Function.comp_def, Set.ncard_eq_toFinset_card'] using hcount

/-- **Finite-sample Monte Carlo certification for randomized smoothing.** For a measurable
classifier into a finite nonempty label set, `σ > 0`, `0 < α < 1`, and sample sizes `n₀, n : ℕ`,
choose a candidate class `c_A` from the first batch's predicted labels by any fixed selector
`select : (Fin n₀ → Y) → Y`. Independently count this class in the second batch and let
`L = clopperPearsonLower n N_A (2 * α)`, the one-sided lower limit with error budget `α` (the
endpoint's parameter divides the error budget by two; when `n = 0`, `L = 0` so CERTIFY always
abstains). For each fixed
first-stage batch, the count has law `Binomial(n, smoothedProb f σ x c_A)`. CERTIFY returns
`some (c_A, σ * cdfQuantile (gaussianReal 0 1) L)` exactly when `1 / 2 < L`, and otherwise
returns `none`. Both batches consist of independent standard Gaussian noises, transformed
to `x + σ • z`. The unconditional probability of returning a certificate for which `c_A`
fails to be the unique most probable class at some perturbation of norm strictly less
than the returned radius is at most `α`; ties count as failures of uniqueness.

Source: J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via
randomized smoothing*, ICML 2019, PMLR 97, 1310–1320, Proposition 2 and Section 3.2,
https://proceedings.mlr.press/v97/cohen19c.html.
The source takes $n_0, n \ge 1$ and chooses an empirically most frequent label in stage 1 (§3.2.2);
the soundness guarantee (abstaining or returning a sound certificate with probability at least
$1 - \alpha$) for any $n_0, n \in \mathbb{N}$ and any label selector `select` is derived here. -/
public theorem certify_failure_probability_le {d n₀ n : ℕ} {Y : Type*}
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (f : EuclideanSpace ℝ (Fin d) → Y) (hf : Measurable f)
    (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (select : (Fin n₀ → Y) → Y) :
    let P := (Measure.pi fun _ : Fin n₀ => stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d)))
    let c_A := fun z₀ : Fin n₀ → EuclideanSpace ℝ (Fin d) =>
      select (fun i => f (x + σ • z₀ i))
    let N_A := fun z : (Fin n₀ → EuclideanSpace ℝ (Fin d)) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) =>
      (Finset.univ.filter fun i => f (x + σ • z.2 i) = c_A z.1).card
    let L := fun z => clopperPearsonLower n (N_A z) (2 * α)
    let certify := fun z => if 1 / 2 < L z then
      some (c_A z.1, σ * cdfQuantile (gaussianReal 0 1) (L z)) else none
    (∀ z₀ : Fin n₀ → EuclideanSpace ℝ (Fin d), ∃ p : unitInterval,
      (p : ℝ) = smoothedProb f σ x (c_A z₀) ∧
        HasLaw (fun z₁ => N_A (z₀, z₁)) (binomial n p)
          (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
    P.real {z | ∃ (a : Y) (R : ℝ), certify z = some (a, R) ∧
      ∃ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < R ∧
        ∃ c : Y, c ≠ a ∧ smoothedProb f σ (x + δ) a ≤ smoothedProb f σ (x + δ) c} ≤ α
    := by
  classical
  let P₀ := Measure.pi fun _ : Fin n₀ => stdGaussian (EuclideanSpace ℝ (Fin d))
  let P₁ := Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))
  let c_A := fun z₀ : Fin n₀ → EuclideanSpace ℝ (Fin d) =>
    select (fun i => f (x + σ • z₀ i))
  let N_A := fun z : (Fin n₀ → EuclideanSpace ℝ (Fin d)) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) =>
    (Finset.univ.filter fun i => f (x + σ • z.2 i) = c_A z.1).card
  let L := fun z => clopperPearsonLower n (N_A z) (2 * α)
  let certify := fun z => if 1 / 2 < L z then
    some (c_A z.1, σ * cdfQuantile (gaussianReal 0 1) (L z)) else none
  change (∀ z₀, ∃ p : unitInterval,
      (p : ℝ) = smoothedProb f σ x (c_A z₀) ∧
        HasLaw (fun z₁ => N_A (z₀, z₁)) (binomial n p) P₁) ∧
    (P₀.prod P₁).real {z | ∃ (a : Y) (R : ℝ), certify z = some (a, R) ∧
      ∃ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < R ∧
        ∃ c : Y, c ≠ a ∧ smoothedProb f σ (x + δ) a ≤ smoothedProb f σ (x + δ) c} ≤ α
  have hlabel : Measurable (fun z : EuclideanSpace ℝ (Fin d) => f (x + σ • z)) :=
    hf.comp (by fun_prop)
  have hlaw : ∀ z₀, ∃ p : unitInterval,
      (p : ℝ) = smoothedProb f σ x (c_A z₀) ∧
        HasLaw (fun z₁ => N_A (z₀, z₁)) (binomial n p) P₁ := by
    intro z₀
    let s := {z : EuclideanSpace ℝ (Fin d) | f (x + σ • z) = c_A z₀}
    have hs : MeasurableSet s := hlabel (measurableSet_singleton _)
    refine ⟨⟨(stdGaussian (EuclideanSpace ℝ (Fin d))).real s,
      ⟨measureReal_nonneg, measureReal_le_one⟩⟩, rfl, ?_⟩
    simpa only [N_A, P₁, s, Set.mem_ofPred_eq] using
      sample_count_hasLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) s hs n
  refine ⟨hlaw, ?_⟩
  have hc_A : Measurable c_A :=
    Measurable.of_discrete.comp
      (measurable_pi_iff.mpr fun i => hlabel.comp (measurable_pi_apply i))
  have hN_A : Measurable N_A := by
    dsimp [N_A]
    simp only [Finset.card_filter]
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.ite
      (measurableSet_eq_fun (hlabel.comp ((measurable_pi_apply i).comp measurable_snd))
        (hc_A.comp measurable_fst)) measurable_const
  have hL : Measurable L :=
    (Measurable.of_discrete : Measurable (fun k : ℕ => clopperPearsonLower n k (2 * α))).comp hN_A
  let bad := {z | smoothedProb f σ x (c_A z.1) < L z}
  have hbad : MeasurableSet bad :=
    measurableSet_lt
      ((Measurable.of_discrete : Measurable (fun a : Y => smoothedProb f σ x a)).comp
        (hc_A.comp measurable_fst)) hL
  have hsubset : {z | ∃ (a : Y) (R : ℝ), certify z = some (a, R) ∧
      ∃ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < R ∧
        ∃ c : Y, c ≠ a ∧ smoothedProb f σ (x + δ) a ≤ smoothedProb f σ (x + δ) c} ⊆ bad := by
    rintro z ⟨a, R, hcert, δ, hδ, c, hc, hfail⟩
    have hhalf : 1 / 2 < L z := by
      by_contra h
      change (if 1 / 2 < L z then
        some (c_A z.1, σ * cdfQuantile (gaussianReal 0 1) (L z)) else none) = some (a, R) at hcert
      rw [ite_eq_right h] at hcert
      cases hcert
    have heq : c_A z.1 = a ∧ σ * cdfQuantile (gaussianReal 0 1) (L z) = R := by
      change (if 1 / 2 < L z then
        some (c_A z.1, σ * cdfQuantile (gaussianReal 0 1) (L z)) else none) = some (a, R) at hcert
      rw [ite_eq_left hhalf] at hcert
      exact Prod.mk.inj (Option.some.inj hcert)
    rcases heq with ⟨rfl, rfl⟩
    change smoothedProb f σ x (c_A z.1) < L z
    by_contra h
    have hA : L z ≤ smoothedProb f σ x (c_A z.1) := le_of_not_gt h
    have hN : N_A z ≤ n := by
      simpa [N_A] using Finset.card_filter_le Finset.univ
        (fun i => f (x + σ • z.2 i) = c_A z.1)
    have hNpos : 1 ≤ N_A z := by
      by_contra h
      have hzero : N_A z = 0 := by omega
      have : L z = 0 := by
        simpa only [L, hzero] using clopperPearsonLower_zero n (α := 2 * α) (by linarith)
      linarith
    have hinterval : L z ∈ Set.Ioo (0 : ℝ) 1 :=
      clopperPearsonLower_mem_Ioo hNpos hN (by linarith) (by linarith)
    exact (not_lt_of_ge hfail)
      (smoothedProb_lt_of_norm_lt_quantile hf hσ hinterval hA hδ hc)
  have hsections : ∀ z₀, P₁ (Prod.mk z₀ ⁻¹' bad) ≤ ENNReal.ofReal α := by
    intro z₀
    obtain ⟨p, hp, hcount⟩ := hlaw z₀
    calc
      P₁ (Prod.mk z₀ ⁻¹' bad) ≤
          P₁ {z₁ | upperTailPValue (binomial n p) (fun z₁ => N_A (z₀, z₁)) z₁ ≤ α} := by
        apply measure_mono
        intro z₁ hz₁
        change smoothedProb f σ x (c_A z₀) < L (z₀, z₁) at hz₁
        change upperTail (binomial n p) (N_A (z₀, z₁)) ≤ α
        rw [upperTail_binomial]
        apply le_of_lt
        by_contra htail
        have hle := clopperPearsonLower_le_of_le_binomTail p.2
          (show (2 * α) / 2 ≤ binomTail n (N_A (z₀, z₁)) p by linarith)
        rw [hp] at hle
        exact (not_le_of_gt hz₁) hle
      _ ≤ ENNReal.ofReal α := isValidPValue_upperTailPValue hcount α ⟨hα0.le, hα1.le⟩
  have hmeasure : (P₀.prod P₁) bad ≤ ENNReal.ofReal α := by
    rw [Measure.prod_apply hbad]
    calc
      (∫⁻ z₀, P₁ (Prod.mk z₀ ⁻¹' bad) ∂P₀) ≤ ∫⁻ _z₀, ENNReal.ofReal α ∂P₀ :=
        lintegral_mono hsections
      _ = ENNReal.ofReal α := by simp [P₀]
  exact (measureReal_mono hsubset).trans (ENNReal.toReal_le_of_le_ofReal hα0.le hmeasure)

end Cslib.MachineLearning.Robustness
