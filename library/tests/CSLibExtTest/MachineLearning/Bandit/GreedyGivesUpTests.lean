/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.GreedyGivesUp
import Mathlib.Tactic.NormNum

/-!
# Tests for greedy play of a coin arm against an arm paying $1/2$

* With a coin arm of mean $3/4$, the greedy policy that breaks ties for the coin arm gives it up
  for good with probability $1/3$, and its regret per round tends to $1/12$; the greedy policy that
  breaks ties for the other arm gives the coin arm up for good with probability $1/2$, and its
  regret per round tends to $1/8$.
* With a coin arm of mean $1$, the greedy policy that breaks ties for the coin arm gives it up with
  probability $0$, and its regret per round tends to $0$.
* The two limits take the value $3/2 - \sqrt 2$ at $p = 1/\sqrt 2$, a point of $(1/2, 1]$, and the
  value $1/8$ at $p = 3/4$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Bandit.GreedyGivesUp

open MeasureTheory ProbabilityTheory Filter Topology unitInterval
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.GreedyGivesUp

-- the coin arm of mean `p` and the arm paying `1 / 2`
private noncomputable def bandit (p : I) : StochasticBandit 2 where
  law := ![bernoulliMeasure 1 0 p, Measure.dirac (1 / 2)]
  isProbabilityMeasure_law a := by
    fin_cases a
    · change IsProbabilityMeasure (bernoulliMeasure (1 : ℝ) 0 p)
      infer_instance
    · change IsProbabilityMeasure (Measure.dirac (1 / 2 : ℝ))
      infer_instance

-- the mean of the rewards of an arm read off a history is measurable in the history
private lemma measurable_mean {t : ℕ} (a : Fin 2) :
    Measurable fun h : History 2 t ↦ histMean h (pullCount a h) a := by
  have hF : Measurable fun q : History 2 t × ℕ ↦ histMean q.1 q.2 a := by
    apply measurable_from_prod_countable_left
    intro s
    dsimp only
    exact measurable_histMean (k := 2) (t := t) s a
  have h := hF.comp (measurable_id'.prodMk (measurable_pullCount a))
  rw [Function.comp_def] at h
  exact h

-- the greedy rule: arm `0`, then arm `1`, then arm `1` exactly when `R` relates the means
private noncomputable def greedy (R : ℝ → ℝ → Prop) [DecidableRel R] (t : ℕ) (h : History 2 t) :
    Fin 2 :=
  if t = 0 then 0 else if t = 1 then 1
  else if R (histMean h (pullCount 0 h) 0) (histMean h (pullCount 1 h) 1) then 1 else 0

private lemma measurable_greedy_lt (t : ℕ) : Measurable (greedy (· < ·) t) := by
  unfold greedy
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact Measurable.ite (measurableSet_lt (measurable_mean 0) (measurable_mean 1))
      measurable_const measurable_const

private lemma measurable_greedy_le (t : ℕ) : Measurable (greedy (· ≤ ·) t) := by
  unfold greedy
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact Measurable.ite (measurableSet_le (measurable_mean 0) (measurable_mean 1))
      measurable_const measurable_const

-- the policy that plays the greedy rule
private noncomputable def policy (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hR : ∀ t, Measurable (greedy R t)) : Policy 2 where
  kernel t := Kernel.deterministic (greedy R t) (hR t)
  isMarkovKernel_kernel _ := inferInstance

private lemma greedy_tie (R : ℝ → ℝ → Prop) [DecidableRel R] {t : ℕ} (ht : 2 ≤ t)
    (h : History 2 t) :
    greedy R t h = 1 ↔ R (histMean h (pullCount 0 h) 0) (histMean h (pullCount 1 h) 1) := by
  unfold greedy
  simp only [show t ≠ 0 by omega, show t ≠ 1 by omega, ↓reduceIte]
  split_ifs with hR
  · exact ⟨fun _ ↦ hR, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 (by decide), fun h' ↦ absurd h' hR⟩

private noncomputable def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

/-- With a coin arm of mean $3/4$ against an arm paying $1/2$, the greedy policy that breaks ties
for the coin arm gives it up for good with probability $1/3$ in the reward-stack model, and its
regret per round tends to $1/12$. -/
example :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (bandit threeQuarters).law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → greedy (· < ·) t (detRun (greedy (· < ·)) x t) = 1} =
      1 / 3 ∧
    Tendsto (fun n : ℕ ↦ regret (bandit threeQuarters)
      (policy (· < ·) measurable_greedy_lt) n / n) atTop (𝓝 (1 / 12)) := by
  have h := givesUp_and_regret_ties_to_coin (p := threeQuarters) (ν := bandit threeQuarters)
    (π := policy (· < ·) measurable_greedy_lt) (by norm_num [threeQuarters]) rfl rfl
    measurable_greedy_lt (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ht h ↦ greedy_tie _ ht h)
  norm_num [threeQuarters] at h
  exact h

/-- With a coin arm of mean $3/4$ against an arm paying $1/2$, the greedy policy that breaks ties
for the other arm gives the coin arm up for good with probability $1/2$ in the reward-stack model,
and its regret per round tends to $1/8$. -/
example :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (bandit threeQuarters).law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → greedy (· ≤ ·) t (detRun (greedy (· ≤ ·)) x t) = 1} =
      1 / 2 ∧
    Tendsto (fun n : ℕ ↦ regret (bandit threeQuarters)
      (policy (· ≤ ·) measurable_greedy_le) n / n) atTop (𝓝 (1 / 8)) := by
  have h := givesUp_and_regret_ties_to_sure (p := threeQuarters) (ν := bandit threeQuarters)
    (π := policy (· ≤ ·) measurable_greedy_le) (by norm_num [threeQuarters]) rfl rfl
    measurable_greedy_le (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ht h ↦ greedy_tie _ ht h)
  norm_num [threeQuarters] at h
  exact h

/-- With a coin arm of mean $1$ against an arm paying $1/2$, the greedy policy that breaks ties for
the coin arm gives it up for good with probability $0$ in the reward-stack model, and its regret
per round tends to $0$. -/
example :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (bandit 1).law).real
        {x | ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → greedy (· < ·) t (detRun (greedy (· < ·)) x t) = 1} = 0 ∧
    Tendsto (fun n : ℕ ↦ regret (bandit 1) (policy (· < ·) measurable_greedy_lt) n / n) atTop
      (𝓝 0) := by
  have h := givesUp_and_regret_ties_to_coin (p := 1) (ν := bandit 1)
    (π := policy (· < ·) measurable_greedy_lt) (by norm_num) rfl rfl
    measurable_greedy_lt (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ht h ↦ greedy_tie _ ht h)
  norm_num at h
  exact h

/-- The limit $(p - 1/2)(1 - p)/p$ takes the value $3/2 - \sqrt 2$ at $p = 1/\sqrt 2$, which lies in
$(1/2, 1]$. -/
example : 1 / √2 ∈ Set.Ioc (1 / 2 : ℝ) 1 ∧
    (1 / √2 - 1 / 2) * ((1 - 1 / √2) / (1 / √2)) = 3 / 2 - √2 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_one (by positivity)]
    linarith
  · field_simp
    nlinarith

/-- The limit $2(p - 1/2)(1 - p)$ takes the value $1/8$ at $p = 3/4$. -/
example : 2 * ((3 / 4 : ℝ) - 1 / 2) * (1 - 3 / 4) = 1 / 8 := by norm_num

end CSLibExtTest.MachineLearning.Bandit.GreedyGivesUp
