/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ReturnDistributionGreedy
import Mathlib.Tactic.NormNum

/-!
# Tests for greedy policies of a return-distribution function

On one state and the actions `true` and `false`:

* with the deterministic returns `1` for `true` and `0` for `false`, the policy that takes `true` is
  greedy, and the uniform policy and the policy that takes `false` are not (negative controls for
  the support condition);
* with equal returns at both actions (a tie), every policy is greedy, the uniform one included;
* the deterministic greedy policy of `exists_ofDet_mem_greedyPolicies` takes `true`;
* a component law without a finite first moment has mean `0` by convention, and the greedy
  policies compare that `0` with the other means; here a law with infinite first moment at `true`
  and mean `-1` at `false` makes the policy that takes `true` greedy.

On an empty set of states, every policy is greedy.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ReturnDistributionGreedy

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  MeasureTheory Finset

/-- The policy that takes the action `b` with probability one. -/
noncomputable def only (b : Bool) : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ => b

theorem only_prob (b : Bool) (x : Unit) (b' : Bool) :
    (only b).prob x b' = if b' = b then 1 else 0 := by
  simp [only, StochasticPolicy.ofDet_prob]

/-- The uniform policy on the two actions. -/
noncomputable def uniform : StochasticPolicy Unit Bool :=
  StochasticPolicy.mix (1 / 2) (by norm_num) (by norm_num) (only true) (only false)

theorem uniform_prob (x : Unit) (b : Bool) : uniform.prob x b = 1 / 2 := by
  rw [uniform, StochasticPolicy.mix_prob, only_prob, only_prob]
  cases b <;> norm_num

/-- The deterministic returns `1` at `true` and `0` at `false`. -/
noncomputable def laws : ReturnDistribution Unit Bool :=
  ReturnDistribution.deterministic fun _ a => if a then 1 else 0

theorem sup'_laws (x : Unit) : univ.sup' univ_nonempty (laws.mean x) = 1 := by
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by cases b <;> simp [laws]
  · exact le_sup'_of_le _ (mem_univ true) (by simp [laws])

/-- The policy that takes `true` is greedy. -/
example : only true ∈ laws.greedyPolicies := by
  rw [ReturnDistribution.mem_greedyPolicies_iff]
  intro x a ha
  rw [sup'_laws]
  cases a <;> simp_all [only_prob, laws]

/-- Negative control: the uniform policy averages the means to `1/2 < 1`. -/
example : uniform ∉ laws.greedyPolicies := by
  intro h
  have := h ()
  rw [sup'_laws, Fintype.sum_bool, uniform_prob, uniform_prob] at this
  simp [laws] at this

/-- Negative control: the policy that takes `false` puts its mass on an action of mean `0 < 1`. -/
example : only false ∉ laws.greedyPolicies := by
  rw [ReturnDistribution.mem_greedyPolicies_iff]
  intro h
  have := h () false (by simp [only_prob])
  rw [sup'_laws] at this
  simp [laws] at this

/-- The deterministic greedy policy takes `true`, the action of maximal mean. -/
example : ∀ σ : Unit → Bool,
    (∀ x, laws.mean x (σ x) = univ.sup' univ_nonempty (laws.mean x)) → σ () = true := by
  intro σ hσ
  have := hσ ()
  rw [sup'_laws] at this
  cases h : σ () <;> simp_all [laws]

example : ∃ σ : Unit → Bool, StochasticPolicy.ofDet σ ∈ laws.greedyPolicies :=
  (laws.exists_ofDet_mem_greedyPolicies).imp fun _ h => h.2

/-- A tie: equal returns at both actions. -/
noncomputable def tied : ReturnDistribution Unit Bool :=
  ReturnDistribution.deterministic fun _ _ => 2

/-- With a tie, every policy is greedy, every mixture of the two actions included. -/
example (π : StochasticPolicy Unit Bool) : π ∈ tied.greedyPolicies := by
  rw [ReturnDistribution.mem_greedyPolicies_iff]
  intro x a _
  apply le_antisymm
  · exact le_sup'_of_le _ (mem_univ a) le_rfl
  · exact sup'_le _ _ fun b _ => by simp [tied]

example : uniform ∈ tied.greedyPolicies := by
  intro x
  rw [Fintype.sum_bool, uniform_prob, uniform_prob]
  have : univ.sup' univ_nonempty (tied.mean x) = 2 :=
    le_antisymm (sup'_le _ _ fun b _ => by simp [tied])
      (le_sup'_of_le _ (mem_univ true) (by simp [tied]))
  rw [this]
  simp [tied]
  norm_num

/-- On an empty set of states, every policy is greedy. -/
example (η : ReturnDistribution Empty Bool) (π : StochasticPolicy Empty Bool) :
    π ∈ η.greedyPolicies := fun x => x.elim

/-- A component law without a finite first moment has mean `0` by convention: with such a law at
`true` and the Dirac mass at `-1` at `false`, the policy that takes `true` is greedy. -/
example (ν : ProbabilityMeasure ℝ) (hν : ¬ Integrable (id : ℝ → ℝ) (ν : Measure ℝ)) :
    let η : ReturnDistribution Unit Bool := fun _ a =>
      if a then ν else ⟨Measure.dirac (-1), inferInstance⟩
    only true ∈ η.greedyPolicies := by
  intro η
  have h1 : η.mean () true = 0 := by
    have hν' : ¬ Integrable (fun x : ℝ => x) (η () true : Measure ℝ) := hν
    exact integral_undef hν'
  have h2 : η.mean () false = -1 := by
    simp [η, ReturnDistribution.mean]
  have hs : univ.sup' univ_nonempty (η.mean ()) = 0 := by
    apply le_antisymm
    · exact sup'_le _ _ fun b _ => by cases b <;> simp [h1, h2]
    · exact le_sup'_of_le _ (mem_univ true) (by rw [h1])
  rw [ReturnDistribution.mem_greedyPolicies_iff]
  intro x a ha
  cases x
  rw [hs]
  cases a <;> simp_all [only_prob]

end CSLibExtTest.Algorithms.Lean.MDP.ReturnDistributionGreedy
