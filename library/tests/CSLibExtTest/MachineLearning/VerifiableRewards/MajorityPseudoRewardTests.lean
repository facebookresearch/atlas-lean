/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.MajorityPseudoReward
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for rewards from a majority vote of the policy

* A softmax policy on $17$ answers with probability $1/10$ on the right answer $0$, $3/20$ on the
  wrong answer $1$ and $1/20$ on each of the others: with the true reward the gradient on the logit
  of the right answer is $9/100$; when the label is the answer $1$ the gradient is $-3/200$ and the
  agreement is $3/4$.
* A softmax policy on two answers with probability $1/3$ on the right answer and $2/3$ on the wrong
  one, independent answers on a product space, and labels equal to the wrong answer when it is the
  strict plurality winner and to the right answer otherwise: as the number of votes grows, the
  gradient on the logit of the right answer tends to $-2/9$ and the agreement to $0$.

The examples have no hypothesis.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.SoftmaxBandit (gradient)
open MathlibExt.Probability.PluralityVote (IsPluralityWinner)

-- The probabilities of the policy on `17` answers.
private noncomputable def probs : Fin 17 → ℝ := fun y =>
  if y = 0 then 1 / 10 else if y = 1 then 3 / 20 else 1 / 20

-- The policy on `17` answers is the softmax of the logarithms of its probabilities.
private theorem softmax_log_probs (y : Fin 17) : softmax (fun y => log (probs y)) y = probs y := by
  have hpos : ∀ y, 0 < probs y := fun y => by
    unfold probs; split_ifs <;> norm_num
  have hsum : ∑ y, probs y = 1 := by
    simp only [probs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.ext_iff]
  simp only [softmax, exp_log (hpos _), hsum, div_one]

/-- A softmax policy on $17$ answers with probability $1/10$ on the right answer $0$, $3/20$ on the
answer $1$ and $1/20$ on each of the others: with the true reward the gradient on the logit of the
right answer is $9/100$; when the label is the answer $1$ the gradient is $-3/200$ and the agreement
is $3/4$. -/
example : gradient 0 (fun y => if y = 0 then 1 else 0) (fun y => log (probs y)) 0 = 9 / 100 ∧
    gradient 0 (fun y => if y = 1 then 1 else 0) (fun y => log (probs y)) 0 = -(3 / 200) ∧
    pseudoRewardAgreement (softmax fun y => log (probs y)) (fun y => if y = 1 then 1 else 0) 0 =
      3 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(gradient_pseudoReward _ _ 0).2.1]
    simp only [softmax_log_probs, ite_true]
    rw [Finset.sum_eq_zero fun b hb => by rw [ite_eq_right (Finset.ne_of_mem_erase hb), zero_mul]]
    norm_num [probs]
  · rw [(gradient_pseudoReward _ _ 0).2.1]
    simp only [softmax_log_probs, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.univ.erase 0) 1,
      ite_eq_left (show (1 : Fin 17) ∈ Finset.univ.erase 0 by simp)]
    norm_num [probs]
  · rw [pseudoRewardAgreement_eq _ _ (sum_softmax _)]
    simp only [softmax_log_probs]
    rw [Finset.sum_eq_single (1 : Fin 17)]
    · norm_num [probs]
    · intro b _ hb; rw [ite_eq_right hb, zero_mul]
    · simp

-- The law of one answer of the policy on two answers: the right answer `true` with probability
-- `1/3`.
private noncomputable def vote : PMF Bool :=
  PMF.ofFintype (fun b => if b then 1 / 3 else 2 / 3) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))

-- The logits of the policy on two answers.
private noncomputable def logits : Bool → ℝ := fun b => if b then log (1 / 3) else log (2 / 3)

-- The policy on two answers is the law of one answer.
private theorem softmax_logits (b : Bool) : softmax logits b = (vote b).toReal := by
  have e1 : exp (log (1 / 3 : ℝ)) = 1 / 3 := exp_log (by norm_num)
  have e2 : exp (log (2 / 3 : ℝ)) = 2 / 3 := exp_log (by norm_num)
  simp only [softmax, logits, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, e1, e2]
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, e1, e2, vote,
    PMF.ofFintype_apply] <;> norm_num [ENNReal.toReal_div]

-- The label: the wrong answer `false` when it is the strict plurality winner, else `true`.
private def label (n : ℕ) (x : Fin n → Bool) : Bool :=
  if IsPluralityWinner x false then false else true

/-- A softmax policy on two answers with probability $1/3$ on the right answer and $2/3$ on the
wrong one, independent answers of this law on the product space, and labels equal to the wrong
answer when it is the strict plurality winner and to the right answer otherwise: as the number of
answers grows, the gradient on the logit of the right answer tends to $-2/9$ and the agreement to
$0$. -/
example : Tendsto (fun n => gradient 0 (fun y =>
      (Measure.infinitePi fun _ : ℕ => vote.toMeasure).real {ω | label n (fun k => ω k) = y})
      logits true) atTop (𝓝 (-(2 / 9))) ∧
    Tendsto (fun n => pseudoRewardAgreement (softmax logits)
      (fun y => (Measure.infinitePi fun _ : ℕ => vote.toMeasure).real
        {ω | label n (fun k => ω k) = y}) true) atTop (𝓝 0) := by
  have hX : ∀ k : ℕ, HasLaw (fun ω : ℕ → Bool => ω k) vote.toMeasure
      (Measure.infinitePi fun _ : ℕ => vote.toMeasure) := fun k =>
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → Bool) => ω k)
      (Measure.infinitePi fun _ : ℕ => vote.toMeasure) :=
    iIndepFun_infinitePi (X := fun _ b => b) fun _ => measurable_id
  have hν : ∀ y, vote.toMeasure.real {y} = softmax logits y := fun y => by
    rw [softmax_logits, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y)]
  have hb : ∀ y, y ≠ false → softmax logits y < softmax logits false := by
    intro y hy
    obtain rfl : y = true := by simpa using hy
    rw [softmax_logits, softmax_logits]
    simp [vote, ENNReal.toReal_div]
    norm_num
  have h := tendsto_plurality_pseudoReward (z := logits) (a := true) (b := false) (by decide) hb hν
    hX hind (L := label) fun n x hx => by simp [label, hx]
  have h1 : softmax logits true * softmax logits false = 2 / 9 := by
    rw [softmax_logits, softmax_logits]; simp [vote, ENNReal.toReal_div]; norm_num
  have h2 : 1 - softmax logits true - softmax logits false = 0 := by
    rw [softmax_logits, softmax_logits]; simp [vote, ENNReal.toReal_div]; norm_num
  rw [h1] at h
  rw [h2] at h
  exact ⟨h.2.2.1, h.2.2.2⟩
