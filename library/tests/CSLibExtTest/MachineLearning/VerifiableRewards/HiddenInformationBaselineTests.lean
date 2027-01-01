/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.HiddenInformationBaseline

/-!
# Baselines that see more than the policy: examples

Exact cases of the baselines that see what the policy does not see:

* an easy and a hard question behind the same visible text: every constant baseline keeps the
  mean `1/20` of the estimate, the baseline equal to the mean reward of the answer gives `0`, and
  the total variances are `41/400`, `1/25` and `0` without a baseline, with the best visible and
  with the best hidden baseline;
* a reward `1` when the answer matches one of two equally likely hidden cases: the best hidden
  baseline is `1/2` in both cases and equals the best visible one, and the mean square is `1/8`
  without a baseline and `1/16` with the best hidden baseline;
* a single hidden value: the best visible baseline is as good as the best hidden one.
-/

namespace CSLibExtTest.MachineLearning.HiddenInformationBaseline

open Finset MathlibExt.Probability.FiniteConditioning
open Cslib.MachineLearning.HiddenInformationBaseline

-- One visible text, two equally likely hidden cases, two equally likely answers.
@[nolint docBlame]
noncomputable def half2 : Unit × Bool → ℝ := fun _ => 1 / 2

-- The policy: both answers with probability `1/2`.
@[nolint docBlame]
noncomputable def halfPolicy : Unit → Bool → ℝ := fun _ _ => 1 / 2

-- The score of the first logit of a softmax policy at equal logits.
@[nolint docBlame]
noncomputable def halfScore : Unit → Bool → ℝ := fun _ a => if a then 1 / 2 else -(1 / 2)

-- The easy and the hard question behind the same text.
@[nolint docBlame]
noncomputable def easyHard : Unit × Bool → Bool → ℝ := fun x a =>
  if x.2 then (if a then 1 else 4 / 5) else (if a then 1 / 5 else 0)

-- Reward `1` when the answer matches the hidden case.
@[nolint docBlame]
noncomputable def matching : Unit × Bool → Bool → ℝ := fun x a => if a = x.2 then 1 else 0

/-- **For the easy and the hard question behind the same text, every constant baseline $c$ keeps
the mean $1/20$ of the estimate, while the baseline equal to the mean reward of the answer gives the
mean $0$.** -/
theorem easy_hard_means (c : ℝ) :
    ∑ x, ∑ a, (half2 x * halfPolicy x.1 a) • ((easyHard x a - c) • halfScore x.1 a) = 1 / 20 ∧
    ∑ x, ∑ a, (half2 x * halfPolicy x.1 a) •
      ((easyHard x a - easyHard x a) • halfScore x.1 a) = 0 := by
  have hg : ∀ o, ∑ a, halfPolicy o a • halfScore o a = 0 := fun o => by
    simp [halfPolicy, halfScore]
  obtain ⟨h1, h2⟩ := baseline_keeps_mean half2 halfPolicy easyHard halfScore hg (fun _ => c)
  refine ⟨?_, h2⟩
  rw [h1]
  simp [Fintype.sum_prod_type, half2, halfPolicy, easyHard, halfScore]
  norm_num

/-- **For the easy and the hard question behind the same text, the total variance of the estimate
is $41/400$ without a baseline, $1/25$ with the best visible baseline and $0$ with the best hidden
baseline.** -/
theorem easy_hard_variances :
    meanSquare half2 halfPolicy easyHard halfScore (fun _ => 0) -
        ‖∑ y, ∑ a, (half2 y * halfPolicy y.1 a) • (easyHard y a • halfScore y.1 a)‖ ^ 2 =
      41 / 400 ∧
    meanSquare half2 halfPolicy easyHard halfScore
        (fun x => bestVisibleBaseline half2 halfPolicy easyHard halfScore x.1) -
        ‖∑ y, ∑ a, (half2 y * halfPolicy y.1 a) • (easyHard y a • halfScore y.1 a)‖ ^ 2 =
      1 / 25 ∧
    meanSquare half2 halfPolicy easyHard halfScore (bestBaseline halfPolicy easyHard halfScore) -
        ‖∑ y, ∑ a, (half2 y * halfPolicy y.1 a) • (easyHard y a • halfScore y.1 a)‖ ^ 2 =
      0 := by
  obtain ⟨-, -, -, h0, hv, hs, hm⟩ := easy_and_hard_question
  rw [show ‖∑ y, ∑ a, (half2 y * halfPolicy y.1 a) • (easyHard y a • halfScore y.1 a)‖ ^ 2 =
    1 / 400 from hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [show meanSquare half2 halfPolicy easyHard halfScore (fun _ => 0) = 21 / 200 from h0]
    norm_num
  · rw [show meanSquare half2 halfPolicy easyHard halfScore
      (fun x => bestVisibleBaseline half2 halfPolicy easyHard halfScore x.1) = 17 / 400 from hv]
    norm_num
  · rw [show meanSquare half2 halfPolicy easyHard halfScore
      (bestBaseline halfPolicy easyHard halfScore) = 1 / 400 from hs]
    norm_num

/-- **When the reward is $1$ if the answer matches the hidden case, with two equally likely hidden
cases and answers, the best hidden baseline is $1/2$ in both cases and equals the best visible
baseline; the mean square is $1/8$ without a baseline and $1/16$ with the best hidden baseline.** -/
theorem matching_worth_nothing :
    bestBaseline halfPolicy matching halfScore ((), true) = 1 / 2 ∧
    bestBaseline halfPolicy matching halfScore ((), false) = 1 / 2 ∧
    bestVisibleBaseline half2 halfPolicy matching halfScore () = 1 / 2 ∧
    meanSquare half2 halfPolicy matching halfScore (fun _ => 0) = 1 / 8 ∧
    meanSquare half2 halfPolicy matching halfScore (bestBaseline halfPolicy matching halfScore) =
      1 / 16 := by
  have hb : ∀ s, bestBaseline halfPolicy matching halfScore ((), s) = 1 / 2 := by
    intro s
    cases s <;> simp [bestBaseline, scoreSq, matching, halfPolicy, halfScore]
  have hbs : bestBaseline halfPolicy matching halfScore = fun _ => 1 / 2 := by
    funext x
    obtain ⟨u, s⟩ := x
    exact hb s
  refine ⟨hb true, hb false, ?_, ?_, ?_⟩
  · simp [bestVisibleBaseline, cellMean, cellMass, hbs, half2]
  · simp [meanSquare, half2, halfPolicy, matching, halfScore]
    norm_num
  · rw [hbs]
    simp [meanSquare, Fintype.sum_prod_type, half2, halfPolicy, matching, halfScore]
    norm_num

/-- **When nothing is hidden, a single hidden value, the best visible baseline is as good as the
best hidden baseline.** Here the weights $\rho(o)$ and $\pi(a \mid o)$ are nonnegative. -/
theorem nothing_hidden {O A : Type*} [Fintype O] [DecidableEq O] [Fintype A]
    (ρ : O × Unit → ℝ) (π : O → A → ℝ) (q : O × Unit → A → ℝ) (g : O → A → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (hπ : ∀ o a, 0 ≤ π o a) :
    meanSquare ρ π q g (fun x => bestVisibleBaseline ρ π q g x.1) =
      meanSquare ρ π q g (bestBaseline π q g) := by
  refine (worth_of_hidden_information ρ π q g hρ hπ).2.2.2.2.2 fun x hx => ?_
  obtain ⟨o, u⟩ := x
  cases u
  have hρ0 : ρ (o, ()) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hx
    exact lt_irrefl 0 hx
  have hcell : univ.filter (fun x : O × Unit => x.1 = o) = {(o, ())} := by
    ext ⟨o', u'⟩
    cases u'
    simp
  simp only [bestVisibleBaseline, cellMean, cellMass, hcell, Finset.sum_singleton]
  field_simp

end CSLibExtTest.MachineLearning.HiddenInformationBaseline
