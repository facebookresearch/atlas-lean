/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.EndRewardAdvantage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for generalized advantage estimates without discount on long answers

* An answer of $3$ tokens with reward $1$, a critic equal to $1/2$ before the end and to $0$ at the
  end, and $\lambda = 1/2$: the estimate of the first token is $1/8$.
* With $\lambda = 19/20$ the weight $\lambda^{999}$ of the reward at the first of $1000$ tokens is
  below $10^{-22}$.
* A stop probability $1/2$ at every token, a reward $1/2$, a critic equal to $1$ before the end and
  to $0$ at the end, and $\lambda = 1/2$: the weighted update of the stop logit per answer is
  $-1/6$.
* With $\alpha = 1$, so with the parameter $\lambda_T = 1 - 1/T$, the weight $\lambda_T^{T - 1}$ of
  the reward at the first token tends to $e^{-1}$.
* Two trajectories of $2$ tokens with weights $1/2$, rewards $1$ and $0$, scores $1$ and $-1$ at
  token $0$, a critic equal to $1/2$ before the end and to $0$ at the end, and $\lambda = 1/2$: the
  weighted update of token $0$ is $1/4$, which is $\lambda$ times the update $1/2$ with the reward
  alone.
* The endpoints: with the stop probability $q = 1$ ($\lambda = 1/2$), and with $\lambda = 1$
  ($q = 1/2$), a reward $1/2$ and a critic equal to $1$ before the end and to $0$ at the end, the
  weighted update of the stop logit per answer is $0$.

Every hypothesis of the examples is proved.
-/

open Filter Topology Cslib.MachineLearning.VerifiableRewards ProbabilityTheory

example : endRewardAdvantage (1 / 2) 1 (fun x : ℕ => if x < 3 then (1 / 2 : ℝ) else 0) id 3 0 =
    1 / 8 := by
  rw [endRewardAdvantage_const (1 / 2) 1 (1 / 2) _ id (by norm_num) (by simp)
    (fun x hx => by simp [hx])]
  norm_num

example : ((19 : ℝ) / 20) ^ 999 < 1 / 10 ^ 22 := by
  have h1 : ((19 : ℝ) / 20) ^ 111 < 1 / 296 := by norm_num
  have h2 := pow_lt_pow_left₀ h1 (by positivity) (show (9 : ℕ) ≠ 0 by norm_num)
  rw [← pow_mul] at h2
  calc ((19 : ℝ) / 20) ^ 999 < (1 / 296) ^ 9 := h2
    _ < 1 / 10 ^ 22 := by norm_num

example : HasSum (fun k : ℕ => geometricTrialsPMF (1 / 2) (k + 1) * ∑ _o : Unit, (1 : ℝ) *
        ∑ t ∈ Finset.range (k + 1), endRewardAdvantage (1 / 2) (1 / 2)
          (fun x : ℕ => if x < k + 1 then (1 : ℝ) else 0) id (k + 1) t *
            stopScore (1 / 2) (k + 1) t) (-1 / 6) := by
  have h := stop_drift (q := 1 / 2) (lam := 1 / 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (O := Unit) (w := fun _ => 1) (ρ := fun _ => 1 / 2) (by simp)
  convert h using 1
  norm_num

example : Tendsto (fun T : ℕ => (1 - 1 / (1 * (T : ℝ))) ^ (T - 1)) atTop (𝓝 (Real.exp (-1))) := by
  have h := tendsto_firstTokenWeight (α := 1) one_pos
  simpa using h

example : ∑ ω : Bool, ((1 / 2 : ℝ) * endRewardAdvantage (1 / 2) (if ω then 1 else 0)
      (fun x : ℕ => if x < 2 then (1 / 2 : ℝ) else 0) id 2 0) • (if ω then (1 : ℝ) else -1) =
    1 / 4 := by
  have h := (endRewardAdvantage_update (Ω := Bool) (E := ℝ) (fun _ => 1 / 2)
    (fun ω => if ω then 1 else 0) (fun x : ℕ => if x < 2 then (1 / 2 : ℝ) else 0) (fun _ => id)
    (fun ω => if ω then 1 else -1) (T := 2) (t := 0) (by norm_num) (fun ω => by simp)).1 (1 / 2)
    (fun k => if k < 2 then 1 / 2 else 0) (fun ω k hk => rfl) (by simp)
  rw [h]
  simp
  norm_num

example : HasSum (fun k : ℕ => geometricTrialsPMF 1 (k + 1) * ∑ _o : Unit, (1 : ℝ) *
        ∑ t ∈ Finset.range (k + 1), endRewardAdvantage (1 / 2) (1 / 2)
          (fun x : ℕ => if x < k + 1 then (1 : ℝ) else 0) id (k + 1) t *
            stopScore 1 (k + 1) t) 0 := by
  have h := stop_drift (q := 1) (lam := 1 / 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (O := Unit) (w := fun _ => 1) (ρ := fun _ => 1 / 2) (by simp)
  convert h using 1
  norm_num

example : HasSum (fun k : ℕ => geometricTrialsPMF (1 / 2) (k + 1) * ∑ _o : Unit, (1 : ℝ) *
        ∑ t ∈ Finset.range (k + 1), endRewardAdvantage 1 (1 / 2)
          (fun x : ℕ => if x < k + 1 then (1 : ℝ) else 0) id (k + 1) t *
            stopScore (1 / 2) (k + 1) t) 0 := by
  have h := stop_drift (q := 1 / 2) (lam := 1) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (O := Unit) (w := fun _ => 1) (ρ := fun _ => 1 / 2) (by simp)
  convert h using 1
  norm_num
