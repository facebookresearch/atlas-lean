/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.PropensityOverfitting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for logged rewards shifted by a constant

Two actions $a$ and $b$, the propensities $\mu(a) = 9/10$ and $\mu(b) = 1/10$, and $4$ logs of
$a$, each with the reward $9/10$:

* the inverse-propensity estimate of a policy is its mass on $a$, so the point mass on $a$
  maximizes it, and it is the only policy that does;
* with the rewards shifted by $-1$ (the losses $1/10$ with their sign changed), the policies that
  maximize the inverse-propensity estimate are exactly those with no mass on $a$, so the point mass
  on $b$ is the only one; the estimated losses of the two point masses are $1/9$ and $0$, so the
  same data give opposite decisions;
* for every shift $c$, $0$ and $-1$ included, every nonnegative function with positive total logged
  weight $\sum_i \pi(a_i)/\mu(a_i)$ has self-normalized estimate at most $9/10 + c$ for the rewards
  shifted by $c$, with equality at the point mass on $a$;
* for the shift $c = -1$, the point mass on $b$ has total logged weight $0$ and self-normalized
  estimate $0$, by $x/0 = 0$, above $9/10 + c = -1/10$.

The examples have no hypothesis; the third holds for every real shift $c$.
-/

namespace Cslib.MachineLearning.Bandit.PropensityOverfitting

open Finset

-- The propensities: `9/10` on `true`, `1/10` on `false`.
private noncomputable def logLaw (a : Bool) : ℝ := if a then 9 / 10 else 1 / 10

-- The 4 logs, all of the action `true`.
private def acts4 : Fin 4 → Bool := fun _ => true

-- The reward `9/10` in every log.
private noncomputable def rews4 : Fin 4 → ℝ := fun _ => 9 / 10

private lemma logLaw_pos (a : Bool) : 0 < logLaw a := by
  cases a <;> norm_num [logLaw]

-- The point mass on an action.
private def point (a₀ : Bool) (a : Bool) : ℝ := if a = a₀ then 1 else 0

-- The inverse-propensity estimate of a policy is its mass on `true`.
private lemma ips_eq (π : Bool → ℝ) : ips logLaw acts4 rews4 π = π true := by
  simp [ips, acts4, rews4, logLaw]

example : (∀ π : Bool → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
      ips logLaw acts4 rews4 π ≤ ips logLaw acts4 rews4 (point true)) ∧
    ∀ π : Bool → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
      (∀ π' : Bool → ℝ, (∀ a, 0 ≤ π' a) → ∑ a, π' a = 1 →
        ips logLaw acts4 rews4 π' ≤ ips logLaw acts4 rews4 π) → π = point true := by
  refine ⟨fun π hπ hπ1 => ?_, fun π hπ hπ1 hmax => ?_⟩
  · rw [ips_eq, ips_eq]
    simp only [Fintype.sum_bool] at hπ1
    simp only [point, ite_true]
    linarith [hπ false]
  · -- no mass on the action never logged
    have hfalse : π false = 0 := by
      by_contra hne
      have hpos : 0 < π false := lt_of_le_of_ne (hπ false) (Ne.symm hne)
      obtain ⟨⟨idx, hidx⟩, -⟩ := ips_maximizers_of_positive logLaw_pos (by norm_num)
        (acts := acts4) (rews := rews4) (fun _ => by norm_num [rews4]) hπ hπ1 hmax false hpos
      simp [acts4] at hidx
    simp only [Fintype.sum_bool, hfalse, add_zero] at hπ1
    funext a
    cases a <;> simp [point, hfalse, hπ1]

example : (∀ π : Bool → ℝ, (∀ a, 0 ≤ π a) →
      ((∀ π' : Bool → ℝ, (∀ a, 0 ≤ π' a) → ∑ a, π' a = 1 →
        ips logLaw acts4 (fun k => rews4 k + -1) π' ≤ ips logLaw acts4 (fun k => rews4 k + -1) π) ↔
      π true = 0)) ∧
    ips logLaw acts4 (fun k => 1 - rews4 k) (point true) = 1 / 9 ∧
    ips logLaw acts4 (fun k => 1 - rews4 k) (point false) = 0 := by
  refine ⟨fun π hπ => ?_, ?_, ?_⟩
  · have h := ips_maximizers_of_negative logLaw_pos (by norm_num) (acts := acts4)
      (rews := fun k => rews4 k + -1) (fun _ => by norm_num [rews4])
      ⟨false, fun _ => by simp [acts4]⟩ hπ
    rw [h]
    simp [acts4]
  · simp [ips, acts4, rews4, logLaw, point]
    norm_num
  · simp [ips, acts4, point]

example (c : ℝ) :
    (∀ π : Bool → ℝ, (∀ a, 0 ≤ π a) → 0 < ∑ k, π (acts4 k) / logLaw (acts4 k) →
      selfNormalized logLaw acts4 (fun k => rews4 k + c) π ≤ 9 / 10 + c) ∧
    selfNormalized logLaw acts4 (fun k => rews4 k + c) (point true) = 9 / 10 + c := by
  have hmean : ProbabilityTheory.groupMean acts4 rews4 true = 9 / 10 := by
    simp [ProbabilityTheory.groupMean, acts4, rews4]
  obtain ⟨h1, h2⟩ := selfNormalized_best logLaw_pos (acts := acts4) (rews := rews4) (a₀ := true)
    ⟨0, rfl⟩ (fun a ⟨idx, hidx⟩ => by simp only [acts4] at hidx; subst hidx; exact le_rfl) c
  rw [hmean] at h1 h2
  exact ⟨h1, h2⟩

example : ∑ k, point false (acts4 k) / logLaw (acts4 k) = 0 ∧
    selfNormalized logLaw acts4 (fun k => rews4 k + -1) (point false) = 0 ∧
    9 / 10 + -1 < (0 : ℝ) := by
  refine ⟨by simp [point, acts4], by simp [selfNormalized, point, acts4], by norm_num⟩

end Cslib.MachineLearning.Bandit.PropensityOverfitting
