/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Finite partially observable Markov decision processes

A finite POMDP adds to a finite Markov decision process a finite set of observations and the
probability of each observation after a transition. The agent never sees the state: a policy
reads only the action-observation history. This module gives the model, its trajectory law from
an initial belief, and the finite-horizon and discounted values of a policy.

The trajectory law here is not an instance of `HistoryPolicy.law` of
`CSLibExt.Algorithms.Lean.MDP.HistoryPolicy`, whose policies read the states: a POMDP policy
reads actions and observations instead, and the observation kernel is a second kernel on top of
the transition. Each trajectory of a POMDP does carry a history of the Markov decision process
on the pairs `S × O`, and identifying the two laws through it is left to a later module.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

/-- **Finite partially observable Markov decision process.** A POMDP on states `S`, actions `A`
and observations `O` is a Markov decision process on `S` and `A`, with rewards `reward s a` and
transition probabilities `prob s a s'`, together with observation probabilities
`obs a s' o`: after action `a` is taken and the next state `s'` is reached, the observation `o`
is drawn with probability `obs a s' o`.

No condition is imposed here: finiteness of the three sets and the stochasticity of the two
probability families are hypotheses of the definitions and results that use them. -/
structure POMDP (S A O K : Type*) extends MDP S A K where
  /-- The probability of observing `o` after action `a` leads to the state `s'`. -/
  obs : A → S → O → K

variable {S A O : Type u}

/-- **Stochastic POMDP.** The transition probabilities are those of a stochastic Markov decision
process, and for every action `a` and state `s'` the observation probabilities `obs a s' o` are
nonnegative and sum to one over the observations. -/
def POMDP.Stochastic [Fintype S] [Fintype O] (M : POMDP S A O ℝ) : Prop :=
  M.toMDP.Stochastic ∧ (∀ a s' o, 0 ≤ M.obs a s' o) ∧ ∀ a s', ∑ o, M.obs a s' o = 1

/-- An action-observation history with `t` completed steps: the empty history at time zero, and
thereafter the preceding history with the action taken and the observation received appended.
This is all a policy sees; the states do not appear. -/
abbrev ObsHistory (A O : Type u) : ℕ → Type u
  | 0 => PUnit
  | t + 1 => ObsHistory A O t × (A × O)

namespace ObsHistory

instance [Fintype A] [Fintype O] (t : ℕ) : Fintype (ObsHistory A O t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ t ih =>
    letI : Fintype (ObsHistory A O t) := ih
    change Fintype (ObsHistory A O t × (A × O))
    infer_instance

end ObsHistory

/-- A trajectory of a POMDP with `t` completed steps: the state at time zero, and thereafter the
preceding trajectory with the action taken, the next state and the observation received
appended. -/
abbrev Trajectory (S A O : Type u) : ℕ → Type u
  | 0 => S
  | t + 1 => Trajectory S A O t × (A × S × O)

namespace Trajectory

instance [Fintype S] [Fintype A] [Fintype O] (t : ℕ) : Fintype (Trajectory S A O t) := by
  induction t with
  | zero => exact ‹Fintype S›
  | succ t ih =>
    letI : Fintype (Trajectory S A O t) := ih
    change Fintype (Trajectory S A O t × (A × S × O))
    infer_instance

/-- The state reached after the last step of a trajectory (its initial state at time zero). -/
def last : (t : ℕ) → Trajectory S A O t → S
  | 0, s => s
  | _ + 1, τ => τ.2.2.1

/-- The action-observation history of a trajectory: what the agent has seen. -/
def obsHistory : (t : ℕ) → Trajectory S A O t → ObsHistory A O t
  | 0, _ => PUnit.unit
  | t + 1, τ => (obsHistory t τ.1, τ.2.1, τ.2.2.2)

/-- The state of a trajectory before its step of index `j`, the state the action of that step is
taken in. -/
def stateAt : (t : ℕ) → Trajectory S A O t → Fin t → S
  | 0, _, j => absurd j.isLt (Nat.not_lt_zero _)
  | t + 1, τ, j =>
    if h : (j : ℕ) < t then stateAt t τ.1 ⟨j, h⟩ else last t τ.1

/-- The action taken at the step of index `j` of a trajectory. -/
def actionAt : (t : ℕ) → Trajectory S A O t → Fin t → A
  | 0, _, j => absurd j.isLt (Nat.not_lt_zero _)
  | t + 1, τ, j =>
    if h : (j : ℕ) < t then actionAt t τ.1 ⟨j, h⟩ else τ.2.1

end Trajectory

/-- **A policy of a POMDP.** It maps each action-observation history to a probability
distribution on the actions; it never sees the state. -/
structure ObsPolicy (A O : Type u) where
  /-- The distribution on actions after an action-observation history with `t` steps. -/
  actionLaw : (t : ℕ) → ObsHistory A O t → PMF A

variable [Fintype S] [Fintype A] [Fintype O]

/-- The probability of a trajectory under the initial belief `b₀`, the policy `π` and the
POMDP's transition and observation probabilities: the initial state has mass `b₀ s₀`, and each
step multiplies by the policy's mass on the action taken, given what the agent has seen, by the
probability of the next state and by the probability of the observation received. -/
noncomputable def POMDP.weight (M : POMDP S A O ℝ) (b₀ : S → ℝ) (π : ObsPolicy A O) :
    (t : ℕ) → Trajectory S A O t → ℝ
  | 0, s => b₀ s
  | t + 1, τ =>
    M.weight b₀ π t τ.1 * (π.actionLaw t (Trajectory.obsHistory t τ.1) τ.2.1).toReal *
      M.prob (Trajectory.last t τ.1) τ.2.1 τ.2.2.1 * M.obs τ.2.1 τ.2.2.1 τ.2.2.2

/-- The masses a `PMF` on a finite type gives its elements sum to one as real numbers. -/
private theorem sum_pmf_toReal (p : PMF A) : ∑ a, (p a).toReal = 1 := by
  have hsum : ∑ a : A, p a = 1 := by
    rw [← PMF.tsum_coe p, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), hsum, ENNReal.toReal_one]

omit [Fintype A] in
/-- The weights of the trajectories with `t` steps are nonnegative. -/
theorem POMDP.weight_nonneg (M : POMDP S A O ℝ) {b₀ : S → ℝ} (π : ObsPolicy A O)
    (hM : M.Stochastic) (hb₀ : ∀ s, 0 ≤ b₀ s) :
    ∀ (t : ℕ) (τ : Trajectory S A O t), 0 ≤ M.weight b₀ π t τ
  | 0, s => hb₀ s
  | t + 1, τ =>
    mul_nonneg (mul_nonneg (mul_nonneg (POMDP.weight_nonneg M π hM hb₀ t τ.1)
      ENNReal.toReal_nonneg)
      (hM.1.1 _ _ _)) (hM.2.1 _ _ _)

/-- The weights of the trajectories with `t` steps sum to one. -/
theorem POMDP.sum_weight (M : POMDP S A O ℝ) {b₀ : S → ℝ} (π : ObsPolicy A O)
    (hM : M.Stochastic) (hb₀ : ∑ s, b₀ s = 1) :
    ∀ t : ℕ, ∑ τ : Trajectory S A O t, M.weight b₀ π t τ = 1
  | 0 => hb₀
  | t + 1 => by
    change (∑ q : Trajectory S A O t × (A × S × O), M.weight b₀ π (t + 1) q) = 1
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun τ _ => ?_).trans (POMDP.sum_weight M π hM hb₀ t)
    rw [Fintype.sum_prod_type]
    have step (a : A) : ∑ q : S × O, M.weight b₀ π (t + 1) (τ, a, q) =
        M.weight b₀ π t τ * (π.actionLaw t (Trajectory.obsHistory t τ) a).toReal := by
      rw [Fintype.sum_prod_type]
      have inner (s : S) : ∑ o, M.weight b₀ π (t + 1) (τ, a, s, o) =
          M.weight b₀ π t τ * (π.actionLaw t (Trajectory.obsHistory t τ) a).toReal *
            M.prob (Trajectory.last t τ) a s := by
        simp only [POMDP.weight, ← Finset.mul_sum, hM.2.2 a s, mul_one]
      simp only [inner, ← Finset.mul_sum, hM.1.2 (Trajectory.last t τ) a, mul_one]
    simp only [step, ← Finset.mul_sum, sum_pmf_toReal, mul_one]

/-- **The trajectory law of a POMDP.** For a stochastic POMDP and an initial belief `b₀` that is
a probability distribution on the states, `trajectoryLaw` is the distribution of the trajectories
with `t` completed steps under the policy `π`: the mass of a trajectory is `POMDP.weight`. -/
noncomputable def POMDP.trajectoryLaw (M : POMDP S A O ℝ) {b₀ : S → ℝ} (π : ObsPolicy A O)
    (hM : M.Stochastic) (hb₀ : (∀ s, 0 ≤ b₀ s) ∧ ∑ s, b₀ s = 1) (t : ℕ) :
    PMF (Trajectory S A O t) :=
  PMF.ofFintype (fun τ => ENNReal.ofReal (M.weight b₀ π t τ)) (by
    have hsplit : ∑ τ : Trajectory S A O t, ENNReal.ofReal (M.weight b₀ π t τ) =
        ENNReal.ofReal (∑ τ : Trajectory S A O t, M.weight b₀ π t τ) :=
      (ENNReal.ofReal_sum_of_nonneg
        (fun τ _ => POMDP.weight_nonneg M π hM hb₀.1 t τ)).symm
    rw [hsplit, POMDP.sum_weight M π hM hb₀.2 t, ENNReal.ofReal_one])

/-- The real mass the trajectory law gives a trajectory is its weight. -/
theorem POMDP.trajectoryLaw_toReal_apply (M : POMDP S A O ℝ) {b₀ : S → ℝ} (π : ObsPolicy A O)
    (hM : M.Stochastic) (hb₀ : (∀ s, 0 ≤ b₀ s) ∧ ∑ s, b₀ s = 1) (t : ℕ)
    (τ : Trajectory S A O t) :
    (M.trajectoryLaw π hM hb₀ t τ).toReal = M.weight b₀ π t τ := by
  simp only [POMDP.trajectoryLaw, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (POMDP.weight_nonneg M π hM hb₀.1 t τ)

/-- **The finite-horizon value of a policy**, with terminal reward zero: the expected total
reward of the first `t` steps of a trajectory, `∑_{j < t} reward (state before step j)
(action of step j)`, under the trajectory law of the POMDP from the belief `b₀`. -/
noncomputable def POMDP.finiteHorizonValue (M : POMDP S A O ℝ) (b₀ : S → ℝ) (π : ObsPolicy A O)
    (t : ℕ) : ℝ :=
  ∑ τ : Trajectory S A O t, M.weight b₀ π t τ *
    ∑ j : Fin t, M.reward (Trajectory.stateAt t τ j) (Trajectory.actionAt t τ j)

/-- **The discounted value of a policy.** For a discount factor `γ`, the sum over the steps `j`
of `γ ^ j` times the expected reward of step `j`, which is computed on the trajectories of
length `j + 1`. The sum is Lean's `tsum`, which is `0` where the series is not summable; the
page takes `γ` in `[0, 1)`, and the summands are then bounded by a geometric series. -/
noncomputable def POMDP.discountedValue (M : POMDP S A O ℝ) (b₀ : S → ℝ) (π : ObsPolicy A O)
    (γ : ℝ) : ℝ :=
  ∑' j : ℕ, γ ^ j *
    ∑ τ : Trajectory S A O (j + 1), M.weight b₀ π (j + 1) τ *
      M.reward (Trajectory.stateAt (j + 1) τ (Fin.last j)) (Trajectory.actionAt (j + 1) τ
        (Fin.last j))

end Cslib.Algorithms.Lean.MarkovDecision
