/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MDPHomomorphism

/-!
# Tests for homomorphisms of Markov decision processes

The examples assume $0 \le \gamma < 1$; the other hypotheses used are proved.

The process $M$ has two absorbing states `true` and `false` and two actions `true` and `false`,
with the reward $1$ for the action named as the state and $0$ for the other. The process
$\bar M$ has one state and two actions, with the rewards $1$ for `true` and $0$ for `false`. The
map to the single state, with $g_s(a)$ the truth of $a = s$, is a homomorphism: it relabels the
actions differently at the two states.

* The two states of $M$ have the same optimal value, $1/(1 - \gamma)$.
* The policy of $\bar M$ that plays `true` is optimal, and its lift, which plays the action named
  as the state, is optimal in $M$.
* The uniform policy of $\bar M$ has a stochastic lift.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.MDPHomomorphism

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Homomorphism

-- The process `M`.
private def swapped : MDP Bool Bool ℝ :=
  ⟨fun s a => if a = s then 1 else 0, fun s _ s' => if s' = s then 1 else 0⟩

-- The process with one state.
private def single : MDP Unit Bool ℝ := ⟨fun _ b => if b then 1 else 0, fun _ _ _ => 1⟩

-- The relabelling of the actions.
private def relabel : Bool → Bool → Bool := fun s a => decide (a = s)

-- `M` has stochastic transitions.
private theorem swapped_stochastic : swapped.Stochastic :=
  ⟨fun _ _ _ => by simp only [swapped]; split_ifs <;> norm_num,
    fun s _ => by cases s <;> simp [swapped]⟩

-- The map to the single state with the relabelling is a homomorphism.
private theorem isHomomorphism : IsHomomorphism swapped single (fun _ => ()) relabel :=
  ⟨fun _ => ⟨true, rfl⟩, fun s b => ⟨if b then s else !s, by cases b <;> cases s <;> rfl⟩,
    fun s a => by cases s <;> cases a <;> simp [swapped, single, relabel],
    fun s a v => by cases v; cases s <;> simp [swapped, single]⟩

-- The optimal value of the process with one state.
private theorem optimalValue_single {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (fun _ : Unit => 1 / (1 - γ)) = optimalValue single γ
      (stochastic_of_isHomomorphism swapped_stochastic isHomomorphism) hγ0 hγ1 := by
  have hγ : (1 : ℝ) - γ ≠ 0 := by linarith
  refine eq_optimalValue_of_bellman_eq _ hγ0 _ (funext fun u => le_antisymm ?_ ?_)
  · refine Finset.sup'_le _ _ fun b _ => ?_
    have : 0 ≤ γ / (1 - γ) := div_nonneg hγ0 (by linarith)
    cases b <;> simp [qValue, single] <;> field_simp <;> nlinarith
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ true))
    simp [qValue, single]
    field_simp
    ring

-- The policy of the single process that plays `true`.
private def playTrue : Unit → Bool → ℝ := fun _ b => if b then 1 else 0

-- The policy of `M` that plays the action named as the state.
private def playState : Bool → Bool → ℝ := fun s a => if a = s then 1 else 0

private theorem playTrue_stochastic : IsRowStochastic playTrue :=
  ⟨fun _ b => by cases b <;> norm_num [playTrue], fun _ => by simp [playTrue]⟩

private theorem playState_stochastic : IsRowStochastic playState :=
  ⟨fun s a => by cases s <;> cases a <;> norm_num [playState], fun s => by
    cases s <;> simp [playState]⟩

-- Test section: the two states of `M` have the same optimal value `1 / (1 - γ)`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : Bool) :
    optimalValue swapped γ swapped_stochastic hγ0 hγ1 s = 1 / (1 - γ) := by
  rw [(optimalValue_eq_of_isHomomorphism swapped_stochastic isHomomorphism hγ0 hγ1).1 s,
    ← optimalValue_single hγ0 hγ1]

-- Test section: the lift of the optimal policy of the single process is optimal in `M`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    stochPolicyValue swapped γ swapped_stochastic hγ0 hγ1 playState playState_stochastic =
      optimalValue swapped γ swapped_stochastic hγ0 hγ1 := by
  have hγ : (1 : ℝ) - γ ≠ 0 := by linarith
  have hl : IsLift (fun _ => ()) relabel playState playTrue := fun s b => by
    cases s <;> cases b <;> simp [playState, playTrue, relabel, Finset.filter]
  refine (stochPolicyValue_eq_of_isLift swapped_stochastic isHomomorphism hγ0 hγ1
    playTrue_stochastic playState_stochastic hl).2 ?_
  rw [← optimalValue_single hγ0 hγ1]
  refine (eq_stochPolicyValue _ hγ0 hγ1 playTrue_stochastic fun u => ?_).symm
  simp [qValue, single, playTrue]
  field_simp
  ring

-- Test section: the uniform policy of the single process has a stochastic lift.
example : ∃ π : Bool → Bool → ℝ, IsRowStochastic π ∧
    IsLift (fun _ => ()) relabel π (fun _ _ => (1 / 2 : ℝ)) :=
  exists_isLift isHomomorphism.2.1 ⟨fun _ _ => by norm_num, fun _ => by simp⟩

end CSLibExtTest.Algorithms.Lean.MDP.MDPHomomorphism
