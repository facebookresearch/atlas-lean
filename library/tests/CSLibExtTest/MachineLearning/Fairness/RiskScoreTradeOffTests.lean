/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Fairness.RiskScoreTradeOff
import Mathlib.Tactic.NormNum

/-!
# Tests for the trade-off between calibration and balance

* Two features with positive rates $1/2$ and $1/4$, in proportions $(1/2, 1/2)$ and
  $(1/4, 3/4)$ in the two groups: the base rates are $3/8$ and $5/16$, prediction is not perfect,
  and no risk assignment with scores in $[0, 1]$ is calibrated within groups and balanced.
* For the same features with the positive rate $1/2$ for both, the base rates are equal and a
  calibrated and balanced assignment exists.

The first example assumes scores in $[0, 1]$ and an assignment $q_\sigma(b) \ge 0$ with
$\sum_b q_\sigma(b) = 1$.
-/

namespace CSLibExtTest.MachineLearning.Fairness.RiskScoreTradeOff

open Cslib.MachineLearning.Fairness.RiskScoreTradeOff

-- the group frequencies of the two features
private noncomputable def freq : Bool → Bool → ℝ := fun t σ =>
  if t then 1 / 2 else if σ then 1 / 4 else 3 / 4

-- the base rates for positive rates `1/2` on the first feature and `1/4` on the second
private theorem baseRate_freq (t : Bool) :
    baseRate freq (fun σ => if σ then 1 / 2 else 1 / 4) t = if t then 3 / 8 else 5 / 16 := by
  cases t <;> simp [baseRate, freq] <;> norm_num

/-- With positive rates $1/2$ and $1/4$, no risk assignment is calibrated within groups and
balanced for both classes. -/
example {B : Type} [Fintype B] (v : B → ℝ) (hv : ∀ b, v b ∈ Set.Icc (0 : ℝ) 1)
    (q : Bool → B → ℝ) (hq0 : ∀ σ b, 0 ≤ q σ b) (hq1 : ∀ σ, ∑ b, q σ b = 1) :
    ¬ (IsCalibratedWithinGroups freq (fun σ => if σ then 1 / 2 else 1 / 4) v q ∧
      IsBalanced freq (fun σ => if σ then 1 / 2 else 1 / 4) v q) := by
  rintro ⟨hcal, hbal⟩
  have h := perfect_or_eq_of_calibrated_balanced (fun t σ => by
      cases t <;> cases σ <;> norm_num [freq])
    (fun σ => ⟨true, by simp [freq]⟩)
    (fun σ => by cases σ <;> norm_num)
    (fun t => by rw [baseRate_freq]; cases t <;> simp <;> norm_num) hv hq0 hq1 hcal hbal
  rcases h with h | h
  · rcases h true with h1 | h1 <;> norm_num at h1
  · rw [baseRate_freq, baseRate_freq] at h
    norm_num at h

/-- With the positive rate $1/2$ for both features, the base rates are equal and a calibrated and
balanced assignment exists. -/
example : ∃ (B : Type) (_ : Fintype B) (v : B → ℝ) (q : Bool → B → ℝ), Function.Injective v ∧
    (∀ b, v b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ σ b, 0 ≤ q σ b) ∧ (∀ σ, ∑ b, q σ b = 1) ∧
    IsCalibratedWithinGroups freq (fun _ => 1 / 2) v q ∧ IsBalanced freq (fun _ => 1 / 2) v q := by
  have hb : ∀ t, baseRate freq (fun _ => (1 / 2 : ℝ)) t = 1 / 2 := fun t => by
    cases t <;> norm_num [baseRate, freq]
  refine exists_calibrated_balanced (fun t => by cases t <;> norm_num [freq]) (fun _ => by norm_num)
    (fun t => by rw [hb]; norm_num) (Or.inr (by rw [hb, hb]))

end CSLibExtTest.MachineLearning.Fairness.RiskScoreTradeOff
