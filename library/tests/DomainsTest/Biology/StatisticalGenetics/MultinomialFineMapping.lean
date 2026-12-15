/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.MultinomialFineMapping
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the coupled configuration prior
-/

open Finset Domains.Biology.StatisticalGenetics.MultinomialFineMapping

-- With `n = 4` SNPs and models of sizes `m = 1`, `l = 2`, there are `C(4,1) C(4,2) = 24` pairs, of
-- which `C(4,1) C(3,2) = 12` are disjoint.
example : ∑ A ∈ sized 4 1, ((sized 4 2).filter (fun B => Disjoint A B)).card = 12 := by
  rw [card_disjoint_pairs]; decide

-- With `n = 4`, `m = 1`, `l = 1`, `κ = 2`: the size-1 partner of a size-1 model is disjoint in
-- `C(3,1) = 3` cases and overlapping in `C(4,1) − C(3,1) = 1`, so the denominator is `3 + 2·1 = 5`
-- and `τ = 4/5`; swapping the weights `1` and `κ` would give `2·3 + 1 = 7`.
example : denom 4 1 1 2 = 5 := by unfold denom; norm_num [Nat.choose]

example : tau 4 1 1 2 = 4 / 5 := by unfold tau denom; norm_num [Nat.choose]

example : (2 : ℝ) * (3 : ℕ).choose 1 + 1 * (((4 : ℕ).choose 1 : ℝ) - (3 : ℕ).choose 1) = 7 := by
  norm_num [Nat.choose]

-- A larger size class: `n = 4`, `m = 1`, `l = 2`, `κ = 3` gives `τ = 6/12 = 1/2`.
example : tau 4 1 2 3 = 1 / 2 := by unfold tau denom; norm_num [Nat.choose]

-- No coupling gives `τ = 1`.
example : tau 4 1 2 1 = 1 := tau_one (by norm_num) 1

-- Size-class mass is preserved at `κ = 3`.
example : ∑ A ∈ sized 4 1, ∑ B ∈ sized 4 2,
      (1 / 4 : ℝ) * (1 / 6) * tau 4 1 2 3 * coupleWeight 3 A B =
    ∑ _A ∈ sized 4 1, ∑ _B ∈ sized 4 2, (1 / 4 : ℝ) * (1 / 6) :=
  size_class_mass 4 1 2 (by norm_num) _ _

-- Total mass: uniform priors over the `2^3 = 8` models of `n = 3` SNPs give coupled mass `1`.
example : ∑ A ∈ (univ : Finset (Fin 3)).powerset, ∑ B ∈ (univ : Finset (Fin 3)).powerset,
      (fun _ : ℕ => (1 / 8 : ℝ)) A.card * (fun _ : ℕ => (1 / 8 : ℝ)) B.card *
        tau 3 A.card B.card 5 * coupleWeight 5 A B = 1 := by
  rw [total_mass 3 (by norm_num) (fun _ => (1 / 8 : ℝ)) (fun _ => (1 / 8 : ℝ))]
  simp

-- The actual weight assignment: `κ` on models that share a variant and `1` on disjoint ones.
example : coupleWeight (n := 4) 2 {0} {0} = 2 := by simp [coupleWeight]

example : coupleWeight (n := 4) 2 {0} {1} = 1 := by simp [coupleWeight]

-- Through `sum_coupleWeight` on a concrete singleton: the size-1 partners of `{0}` in `Fin 4` carry
-- total weight `3·1 + 1·2 = 5` (swapping the branches would give `7`).
example : ∑ B ∈ sized 4 1, coupleWeight 2 ({0} : Finset (Fin 4)) B = 5 := by
  rw [sum_coupleWeight (by rfl) 1 2]; unfold denom; norm_num [Nat.choose]

/-! Tests for the exact multinomial model and posterior algebra. -/

private def asymmetricConfiguration : Configuration (Fin 2) (Fin 2) := fun d =>
  if d = 0 then {0} else {1}

private noncomputable def asymmetricEffect (d v : Fin 2) : ℝ :=
  if d = 0 then (if v = 0 then Real.log 2 else Real.log 5)
  else if v = 1 then Real.log 3 else Real.log 7

private noncomputable def selectedOnlyEffect (d v : Fin 2) : ℝ :=
  if d = 0 then (if v = 0 then Real.log 2 else 0)
  else if v = 1 then Real.log 3 else 0

private def unitGenotype {Sample : Type*} : Sample → Fin 2 → ℝ := fun _ _ => 1

private lemma exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
private lemma exp_log_three : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)

-- The selected variant contributes to each disease's predictor, with a different value for each
-- disease.
example : linearPredictor asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (0 : Fin 1) (0 : Fin 2) = Real.log 2 := by
  norm_num [linearPredictor, asymmetricConfiguration, asymmetricEffect, unitGenotype]

example : linearPredictor asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (0 : Fin 1) (1 : Fin 2) = Real.log 3 := by
  norm_num [linearPredictor, asymmetricConfiguration, asymmetricEffect, unitGenotype]

-- The nonselected variant has a nonzero effect and genotype, but changing its effect to zero does not
-- change the predictor.
example : 0 < asymmetricEffect 0 1 ∧ unitGenotype (0 : Fin 1) 1 = 1 ∧
    linearPredictor asymmetricConfiguration (fun _ => 0) asymmetricEffect
        unitGenotype (0 : Fin 1) (0 : Fin 2) =
      linearPredictor asymmetricConfiguration (fun _ => 0) selectedOnlyEffect
        unitGenotype (0 : Fin 1) (0 : Fin 2) := by
  constructor
  · simpa [asymmetricEffect] using Real.log_pos (by norm_num : (1 : ℝ) < 5)
  constructor
  · rfl
  · norm_num [linearPredictor, asymmetricConfiguration, asymmetricEffect, selectedOnlyEffect,
      unitGenotype]

-- The control and two disease probabilities are distinct: weights `1`, `2`, and `3` normalize by
-- `6`. This detects a wrong disease index or swapped control/disease roles.
example : multinomialProbability asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (0 : Fin 1) none = 1 / 6 := by
  norm_num [multinomialProbability, multinomialNormalizer, linearPredictor,
    asymmetricConfiguration, asymmetricEffect, unitGenotype, Fin.sum_univ_two, exp_log_two,
    exp_log_three]

example : multinomialProbability asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (0 : Fin 1) (some 0) = 1 / 3 := by
  norm_num [multinomialProbability, multinomialNormalizer, linearPredictor,
    asymmetricConfiguration, asymmetricEffect, unitGenotype, Fin.sum_univ_two, exp_log_two,
    exp_log_three]

example : multinomialProbability asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (0 : Fin 1) (some 1) = 1 / 2 := by
  norm_num [multinomialProbability, multinomialNormalizer, linearPredictor,
    asymmetricConfiguration, asymmetricEffect, unitGenotype, Fin.sum_univ_two, exp_log_two,
    exp_log_three]

-- Conditioning disease `0` against control gives logistic probability `2 / (1 + 2)`.
example : conditionalDiseaseProbability asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (0 : Fin 1) (0 : Fin 2) = 2 / 3 := by
  norm_num [conditionalDiseaseProbability, linearPredictor, asymmetricConfiguration,
    asymmetricEffect, unitGenotype, exp_log_two]

-- Conditionally independent control and disease-`0` observations have likelihood `(1/6) · (1/3)`.
example : multinomialLikelihood asymmetricConfiguration (fun _ => 0) asymmetricEffect
    unitGenotype (fun i : Fin 2 => if i = 0 then none else some 0) = 1 / 18 := by
  norm_num [multinomialLikelihood, multinomialProbability, multinomialNormalizer, linearPredictor,
    asymmetricConfiguration, asymmetricEffect, unitGenotype, Fin.prod_univ_two, Fin.sum_univ_two,
    exp_log_two, exp_log_three]

private def firstEvidence (A : Finset (Fin 1)) : ℝ := if A = ∅ then 1 else 2
private def secondEvidence (B : Finset (Fin 1)) : ℝ := if B = ∅ then 1 else 3

private lemma allModels_one : allModels 1 = {∅, {0}} := by decide

private lemma score_empty_empty :
    pairScore 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence ∅ ∅ = 1 := by
  norm_num [pairScore, pairPriorWeight, firstEvidence, secondEvidence, tau, denom, coupleWeight,
    Nat.choose]

private lemma score_empty_singleton :
    pairScore 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence ∅ {0} = 3 := by
  norm_num [pairScore, pairPriorWeight, firstEvidence, secondEvidence, tau, denom, coupleWeight,
    Nat.choose]

private lemma score_singleton_empty :
    pairScore 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence {0} ∅ = 2 := by
  norm_num [pairScore, pairPriorWeight, firstEvidence, secondEvidence, tau, denom, coupleWeight,
    Nat.choose]

private lemma score_singleton_singleton :
    pairScore 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence {0} {0} = 6 := by
  norm_num [pairScore, pairPriorWeight, firstEvidence, secondEvidence, tau, denom, coupleWeight,
    Nat.choose]

-- For `n = 1` and `κ = 2`, the overlapping singleton receives `τ = 1/2` and weight `2`.
-- With second-disease evidence `1` on `∅` and `3` on `{0}`, its baseline and overlap parts are
-- `5/2` and `3/2`, while their overlap-corrected sum is `4`.
example : partnerBaseEvidence 1 2 (fun _ => 1) secondEvidence {0} = 5 / 2 := by
  unfold partnerBaseEvidence
  rw [allModels_one]
  norm_num [secondEvidence, tau, denom, Nat.choose]

example : partnerOverlapEvidence 1 2 (fun _ => 1) secondEvidence {0} = 3 / 2 := by
  unfold partnerOverlapEvidence
  rw [allModels_one]
  norm_num [secondEvidence, tau, denom, Nat.choose]

example : partnerWeightedEvidence 1 2 (fun _ => 1) secondEvidence {0} = 4 := by
  unfold partnerWeightedEvidence
  rw [allModels_one]
  norm_num [secondEvidence, tau, denom, coupleWeight, Nat.choose]

private lemma marginalScore_empty :
    marginalScoreFirst 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence ∅ = 4 := by
  unfold marginalScoreFirst
  rw [allModels_one]
  norm_num [score_empty_empty, score_empty_singleton]

private lemma marginalScore_singleton :
    marginalScoreFirst 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence {0} = 8 := by
  unfold marginalScoreFirst
  rw [allModels_one]
  norm_num [score_singleton_empty, score_singleton_singleton]

private lemma pairNormalizer_value :
    pairNormalizer 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence = 12 := by
  unfold pairNormalizer
  rw [allModels_one]
  norm_num [marginalScore_empty, marginalScore_singleton]

-- The four model-pair scores are `1`, `3`, `2`, and `6`, so the normalizer is `12`, the overlapping
-- pair has posterior `1/2`, and the first-disease marginals are `1/3` and `2/3`.
example : pairNormalizer 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence = 12 :=
  pairNormalizer_value

example : pairPosterior 1 2 (fun _ => 1) (fun _ => 1) firstEvidence secondEvidence {0} {0} =
    1 / 2 := by
  norm_num [pairPosterior, score_singleton_singleton, pairNormalizer_value]

example : marginalPosteriorFirst 1 2 (fun _ => 1) (fun _ => 1)
    firstEvidence secondEvidence ∅ = 1 / 3 := by
  rw [marginalPosteriorFirst_eq]
  norm_num [marginalScore_empty, pairNormalizer_value]

example : marginalPosteriorFirst 1 2 (fun _ => 1) (fun _ => 1)
    firstEvidence secondEvidence {0} = 2 / 3 := by
  rw [marginalPosteriorFirst_eq]
  norm_num [marginalScore_singleton, pairNormalizer_value]
