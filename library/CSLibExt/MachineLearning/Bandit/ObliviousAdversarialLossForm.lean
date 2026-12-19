/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial

/-!
# Oblivious adversarial bandits: the regret in loss form

With the losses `y_{t,i} = 1 - x_{t,i}` in place of the rewards `x_{t,i}` of a reward table `x`,
the regret of a policy is the expected total loss of the arms it chooses minus the smallest total
loss of a fixed arm (Lattimore and Szepesvári, Section 11.2):

  `R_n(π, x) = 𝔼[∑_t y_{t,A_t}] - min_i ∑_t y_{t,i}`.

A policy that observes losses instead of rewards can read each observed loss `ℓ` as the reward
`1 - ℓ`. On the loss table it then chooses its arms with the same law as the reward policy on the
reward table, so its regret in loss form is the regret in reward form.

## Main definitions

* `lossRegret π y`: the regret `𝔼[∑_t y_{t,A_t}] - min_i ∑_t y_{t,i}` of a policy `π` that plays
  on the loss table `y` and observes the losses of the arms it chooses, the arms `(A_1, …, A_n)`
  having the action law of `π` on `y`.
* `lossPolicy π`: the policy that reads each observed loss `ℓ` as the reward `1 - ℓ` and follows
  `π`.

## Main statements

* `regret_eq_expect_sub_inf'`: the regret `R_n(π, x)` is the expected total loss
  `𝔼[∑_t (1 - x_{t,A_t})]` under the action law of `π` on `x`, minus the smallest total loss
  `min_i ∑_t (1 - x_{t,i})` of a fixed arm.
* `actionLaw_lossPolicy`: on the loss table `1 - x`, the policy `lossPolicy π` has the action law
  of `π` on `x`.
* `regret_eq_lossRegret`: the regret `R_n(π, x)` is the loss regret of `lossPolicy π` on the loss
  table `1 - x`.

The identities hold for every real table. The source takes the rewards and the losses in `[0, 1]`;
the table `x` takes its values in `[0, 1]` exactly when `1 - x` does.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 11.1 (adversarial bandits and the regret (11.1)) and Section 11.2 (the losses
  `y_{ti} = 1 - x_{ti}`).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k n : ℕ}

/-- **Regret in loss form** (Lattimore and Szepesvári, Section 11.2). Fix `k ≥ 1` arms, a horizon
`n`, a loss table `y = (y_{t,i})` fixed in advance by the adversary and a policy `π` that plays on
`y` and observes the loss `y_{t,A_t}` of the arm it chooses. The regret of `π` in loss form is
`𝔼[∑_t y_{t,A_t}] - min_i ∑_t y_{t,i}`, where `(A_1, …, A_n)` has the action law of `π` on `y`
(`actionLaw π y`) and the expectation is the expectation under that probability mass function
(`PMF.expect`). Rounds and arms are counted from `0`: the source's `y_{t,i}` is
`y (t - 1) (i - 1)`. -/
noncomputable def lossRegret [NeZero k] (π : Policy k) (y : Fin n → Fin k → ℝ) : ℝ :=
  (actionLaw π y).expect (fun a ↦ ∑ t, y t (a t)) - univ.inf' univ_nonempty (fun i ↦ ∑ t, y t i)

/-- **Loss form of a policy.** The policy `lossPolicy π` plays on a loss table: it reads each
observed loss `ℓ` in its history as the reward `1 - ℓ`, and chooses its next arm with the law that
`π` gives at the resulting history of arms and rewards. -/
def lossPolicy (π : Policy k) : Policy k :=
  fun t h ↦ π t fun s ↦ ((h s).1, 1 - (h s).2)

/-- **Regret in reward form as expected loss minus the smallest loss.** Fix `k ≥ 1` arms, a horizon
`n`, a real reward table `x` and a policy `π`. With the losses `y_{t,i} = 1 - x_{t,i}` and the arms
`(A_1, …, A_n)` distributed by the action law of `π` on `x`,
`R_n(π, x) = 𝔼[∑_t y_{t,A_t}] - min_i ∑_t y_{t,i}`. -/
theorem regret_eq_expect_sub_inf' [NeZero k] (π : Policy k) (x : Fin n → Fin k → ℝ) :
    regret π x = (actionLaw π x).expect (fun a ↦ ∑ t, (1 - x t (a t))) -
      univ.inf' univ_nonempty (fun i ↦ ∑ t, (1 - x t i)) := by
  unfold regret
  have h_sum : ∀ a : Fin n → Fin k,
      ∑ t, (1 - x t (a t)) = (n : ℝ) - ∑ t, x t (a t) := by
    intro a
    rw [Finset.sum_sub_distrib]
    simp
  have h_arm : ∀ i : Fin k,
      ∑ t, (1 - x t i) = (n : ℝ) - ∑ t, x t i := by
    intro i
    rw [Finset.sum_sub_distrib]
    simp
  have h_fun : (fun a : Fin n → Fin k ↦ ∑ t, (1 - x t (a t))) =
      (fun a ↦ (n : ℝ) - ∑ t, x t (a t)) := funext h_sum
  have h_far : (fun i : Fin k ↦ ∑ t, (1 - x t i)) =
      (fun i ↦ (n : ℝ) - ∑ t, x t i) := funext h_arm
  have h_exp : (actionLaw π x).expect (fun a ↦ ∑ t, (1 - x t (a t))) =
      (n : ℝ) - (actionLaw π x).expect (fun a ↦ ∑ t, x t (a t)) := by
    rw [h_fun]
    have h_eq : (fun a : Fin n → Fin k ↦ (n : ℝ) - ∑ t, x t (a t)) =
        (fun _ ↦ (n : ℝ)) + (fun a ↦ (-1) * ∑ t, x t (a t)) := by
      funext a
      simp
      ring
    rw [h_eq, PMF.expect_add, PMF.expect_const, PMF.expect_const_mul]
    ring
  have h_inf : univ.inf' univ_nonempty (fun i ↦ ∑ t, (1 - x t i)) =
      (n : ℝ) - univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) := by
    rw [h_far]
    obtain ⟨j, hj_mem, hj_eq⟩ :=
      Finset.exists_mem_eq_sup' univ_nonempty (fun i ↦ ∑ t, x t i)
    apply le_antisymm
    · rw [Finset.inf'_le_iff]
      exact ⟨j, hj_mem, le_of_eq (by rw [hj_eq])⟩
    · rw [Finset.le_inf'_iff]
      intro i hi
      have h_le : (∑ t, x t i) ≤
          univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) :=
        Finset.le_sup' (fun i ↦ ∑ t, x t i) hi
      linarith
  rw [h_exp, h_inf]
  ring

/-- **Action law of the loss form of a policy.** On the loss table `y = 1 - x`, the policy
`lossPolicy π` observes the losses `1 - x_{t,A_t}` and reads them as the rewards `x_{t,A_t}`, so it
chooses its arms with the action law of `π` on `x`. -/
theorem actionLaw_lossPolicy (π : Policy k) (x : Fin n → Fin k → ℝ) :
    actionLaw (lossPolicy π) (fun t i ↦ 1 - x t i) = actionLaw π x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [actionLaw_succ, actionLaw_succ]
    have h_init : Fin.init (fun t i ↦ 1 - x t i) =
        fun t i ↦ 1 - Fin.init x t i := rfl
    rw [h_init, ih]
    congr 1
    funext a
    have h_hist : (fun s ↦ ((history
        (fun t i ↦ 1 - Fin.init x t i) a s).1,
        1 - (history (fun t i ↦ 1 - Fin.init x t i) a s).2)) =
        history (Fin.init x) a := by
      funext s
      simp [sub_sub_cancel]
    have h_pol : lossPolicy π n
        (history (fun t i ↦ 1 - Fin.init x t i) a) =
        π n (history (Fin.init x) a) := by
      unfold lossPolicy
      rw [h_hist]
    rw [h_pol]

/-- **Regret in reward form equals regret in loss form** (Lattimore and Szepesvári, Section
11.2). Fix `k ≥ 1` arms, a horizon `n`, a real reward table `x` and a policy `π`. The regret of `π`
on `x` is the loss regret, on the loss table `y = 1 - x`, of the policy `lossPolicy π` that reads
each observed loss `ℓ` as the reward `1 - ℓ` and follows `π`. -/
theorem regret_eq_lossRegret [NeZero k] (π : Policy k) (x : Fin n → Fin k → ℝ) :
    regret π x = lossRegret (lossPolicy π) (fun t i ↦ 1 - x t i) := by
  unfold lossRegret
  rw [actionLaw_lossPolicy, ← regret_eq_expect_sub_inf']

end Cslib.MachineLearning.Bandit.Adversarial
