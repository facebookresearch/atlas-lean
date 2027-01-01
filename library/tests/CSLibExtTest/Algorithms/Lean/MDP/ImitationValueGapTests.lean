/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ImitationValueGap

/-!
# Tests for the value lost by imitating a policy

The bound on imitation on the expert's states is attained. From the start state `0`, action
`true` pays `1` and moves to the absorbing state `1`, which pays `1`; action `false` pays `0` and
moves to the absorbing state `2`, which pays `0`. The expert always plays `true`; the learner
plays `false` with probability `δ` in the start state and `true` elsewhere. From the start state,
the expert earns `1 / (1 - γ)`, the learner `(1 - δ) / (1 - γ)`, the rewards span `1`, and the
expert visits the start state once, so `ε = (1 - γ) δ`: the value lost, `δ / (1 - γ)`, equals
`ε / (1 - γ)²`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ImitationValueGap

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  StochasticPolicy MathlibExt.Probability.MarkovMixing

/-- From the start state `0`, action `true` pays `1` and moves to the absorbing state `1`, which
pays `1`; action `false` pays `0` and moves to the absorbing state `2`, which pays `0`. -/
noncomputable def fork : MDP (Fin 3) Bool ℝ :=
  ⟨fun s a => if s = 0 then (if a then 1 else 0) else if s = 1 then 1 else 0,
    fun s a => if s = 0 then (if a then ![0, 1, 0] else ![0, 0, 1])
      else if s = 1 then ![0, 1, 0] else ![0, 0, 1]⟩

theorem fork_stochastic : fork.Stochastic :=
  ⟨fun s a s' => by fin_cases s <;> cases a <;> fin_cases s' <;> simp [fork],
    fun s a => by fin_cases s <;> cases a <;> simp [fork, Fin.sum_univ_three]⟩

/-- The expert always plays `true`. -/
noncomputable def expert : StochasticPolicy (Fin 3) Bool := ofDet fun _ => true

/-- The learner plays `false` with probability `δ` in the start state, and `true` otherwise. -/
noncomputable def learner (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : StochasticPolicy (Fin 3) Bool :=
  mix δ hδ0 hδ1 expert (ofDet fun s => decide (s ≠ 0))

/-- The weights of the start state. -/
def start : Fin 3 → ℝ := fun s => if s = 0 then 1 else 0

variable {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)

theorem stochValue_expert :
    stochValue fork γ fork_stochastic hγ0 hγ1 expert = ![1 / (1 - γ), 1 / (1 - γ), 0] := by
  have hd : 1 - γ ≠ 0 := by linarith
  refine (eq_stochValue fork_stochastic hγ0 hγ1 _ fun s => ?_).symm
  fin_cases s <;> simp [expert, ofDet_prob, qValue, fork, Fin.sum_univ_three] <;> field_simp <;>
    ring

theorem stochValue_learner :
    stochValue fork γ fork_stochastic hγ0 hγ1 (learner δ hδ0 hδ1) =
      ![(1 - δ) / (1 - γ), 1 / (1 - γ), 0] := by
  have hd : 1 - γ ≠ 0 := by linarith
  refine (eq_stochValue fork_stochastic hγ0 hγ1 _ fun s => ?_).symm
  fin_cases s <;> simp [learner, expert, mix_prob, ofDet_prob, qValue, fork, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem tvDist_learner (s : Fin 3) :
    tvDist (expert.prob s) ((learner δ hδ0 hδ1).prob s) = ![δ, 0, 0] s := by
  fin_cases s <;> simp [tvDist, learner, expert, mix_prob, ofDet_prob, abs_of_nonneg hδ0]
  ring

/-- The expert visits the start state once, so the imitation error is `(1 - γ) δ`. -/
theorem imitation_error :
    ∑ s, (∑ s₀, start s₀ * occupancy fork_stochastic hγ0 hγ1 expert s₀ s) *
      tvDist (expert.prob s) ((learner δ hδ0 hδ1).prob s) = (1 - γ) * δ := by
  have hW : ![δ, 0, 0] = mrpValue (policyKernel fork expert)
      (policyKernel_mem fork_stochastic expert) hγ0 hγ1 ![δ, 0, 0] :=
    eq_mrpValue _ hγ0 hγ1 fun s => by
      fin_cases s <;> simp [policyKernel, expert, ofDet_prob, fork, Fin.sum_univ_three]
  simp only [start, Fin.sum_univ_three, Fin.isValue, ite_mul, one_mul, zero_mul, tvDist_learner]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero]
  have := sum_visitation_mul (policyKernel_mem fork_stochastic expert) hγ0 hγ1 ![δ, 0, 0] 0
  rw [← hW, Fin.sum_univ_three] at this
  simpa [occupancy] using this

theorem iSup_reward : ⨆ s, ⨆ a, fork.reward s a = 1 :=
  le_antisymm (ciSup_le fun s => ciSup_le fun a => by fin_cases s <;> cases a <;> simp [fork])
    (le_ciSup_of_le (Finite.bddAbove_range _) 1
      (le_ciSup_of_le (Finite.bddAbove_range _) true (by simp [fork])))

theorem iInf_reward : ⨅ s, ⨅ a, fork.reward s a = 0 :=
  le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) 2
      (ciInf_le_of_le (Finite.bddBelow_range _) true (by simp [fork])))
    (le_ciInf fun s => le_ciInf fun a => by fin_cases s <;> cases a <;> simp [fork])

/-- The bound on imitation on the expert's states holds with equality. -/
example :
    |∑ s₀, start s₀ * stochValue fork γ fork_stochastic hγ0 hγ1 expert s₀ -
        ∑ s₀, start s₀ * stochValue fork γ fork_stochastic hγ0 hγ1 (learner δ hδ0 hδ1) s₀| =
      ((⨆ s, ⨆ a, fork.reward s a) - ⨅ s, ⨅ a, fork.reward s a) *
        (∑ s, (∑ s₀, start s₀ * occupancy fork_stochastic hγ0 hγ1 expert s₀ s) *
          tvDist (expert.prob s) ((learner δ hδ0 hδ1).prob s)) / (1 - γ) ^ 2 := by
  have hd : 0 < 1 - γ := by linarith
  rw [imitation_error, iSup_reward, iInf_reward, stochValue_expert, stochValue_learner]
  simp only [start, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, one_mul, Fin.reduceEq,
    zero_mul, add_zero, Matrix.cons_val_zero]
  rw [show 1 / (1 - γ) - (1 - δ) / (1 - γ) = δ / (1 - γ) by ring,
    abs_of_nonneg (div_nonneg hδ0 hd.le)]
  field_simp
  ring

end CSLibExtTest.Algorithms.Lean.MDP.ImitationValueGap
