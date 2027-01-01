/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.CumulativeReward

/-!
# Tests for the expected cumulative reward to reach a target

The process has states `false` and `true` and actions `false` and `true`: in a state `u` the action
`a` leads to `u || a`. The action `true` costs `1`, everything else is free, and the target is
`{true}`. The self-loop at `false` is free, but a path that takes it forever has cumulative reward
`∞`, so the minimal expected reward from `false` is `1` and not `0`, and the maximal one is `∞`.
-/

namespace CSLibExtTest.Logics.Probabilistic.CumulativeReward

open MeasureTheory Set Cslib.Probabilistic Cslib.Probabilistic.CumulativeReward
open MarkovDecisionProcessWanted RegularSafetyPropertyWanted AdversaryPathLaw
open scoped ENNReal

/-- The process in which the action `a` leads from `u` to `u || a`. -/
private noncomputable def switch : MDP Bool Bool Unit where
  initial := false
  transition u a := some (PMF.pure (u || a))
  label _ := ∅
  no_deadlocks _ := ⟨false, _, rfl⟩

/-- The action `true` costs `1`, everything else is free. -/
private def reward : RewardStructure switch where
  state _ := 0
  action p := if p.2 then 1 else 0

private theorem weight_switch (u a t : Bool) :
    weight switch u a t = if t = (u || a) then 1 else 0 := by
  rw [weight_of_transition_eq_some (p := PMF.pure (u || a)) rfl, PMF.pure_apply]
  split_ifs <;> rfl

private theorem states_succ {s : Bool} (x : InfinitePath switch s) (n : ℕ) :
    x.states (n + 1) = (x.states n || x.actions n) := by
  by_contra h
  have := x.step_pos n
  rw [weight_switch, ite_eq_right h] at this
  exact this.ne rfl

-- The path law exists.
private noncomputable def L : PathLaw switch := adversaryPathLaw switch

-- From a target state the reward is zero.
example (σ : Adversary switch) : expectedReward L σ true reward {true} = 0 := by
  have h (x : InfinitePath switch true) : cumulativeReward reward {true} x = 0 := by
    have h0 : x.states 0 ∈ ({true} : Set Bool) := x.starts
    have hk : sInf {k | x.states k ∈ ({true} : Set Bool)} = 0 := Nat.sInf_eq_zero.2 (.inl h0)
    rw [cumulativeReward, ite_eq_left ⟨0, h0⟩, hk]
    rfl
  simp [expectedReward, h]

/-- The cumulative reward of every path from `false` is at least one: the last action before the
target costs one, and a path that never reaches the target has infinite reward. -/
private theorem one_le_cumulativeReward (x : InfinitePath switch false) :
    1 ≤ cumulativeReward reward {true} x := by
  unfold cumulativeReward
  split_ifs with h
  swap
  · exact le_top
  have hmem : x.states (sInf {k | x.states k ∈ ({true} : Set Bool)}) = true :=
    Nat.sInf_mem (s := {k | x.states k ∈ ({true} : Set Bool)}) h
  obtain ⟨n, hn⟩ : ∃ n, sInf {k | x.states k ∈ ({true} : Set Bool)} = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    rw [h0, x.starts] at hmem
    exact Bool.false_ne_true hmem
  have hlt : x.states n = false := by
    have := Nat.notMem_of_lt_sInf (s := {k | x.states k ∈ ({true} : Set Bool)}) (m := n) (by omega)
    simpa using this
  rw [hn, states_succ, hlt, Bool.false_or] at hmem
  rw [hn, Finset.sum_range_succ]
  refine le_trans ?_ le_add_self
  simp [reward, hmem]

-- A free self-loop does not make the minimum zero.
private theorem one_le_min : 1 ≤ minExpectedReward L false reward {true} :=
  le_iInf fun σ ↦ by
    have := L.isProbabilityMeasure σ false
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂L.μ σ false := by simp
      _ ≤ _ := lintegral_mono one_le_cumulativeReward

/-- The adversary that always takes the action `a`. -/
private noncomputable def always (a : Bool) : Adversary switch where
  actionLaw _ := PMF.pure a
  admissible _ _ _ := ⟨_, rfl⟩

/-- Under `always a`, every action is `a` almost surely. -/
private theorem ae_actions (a : Bool) (n : ℕ) :
    ∀ᵐ x ∂L.μ (always a) false, x.actions n = a := by
  have h := lintegral_hist_step (s := false) L (always a) n fun _ b _ ↦ if b = a then 0 else 1
  have h0 : ∫⁻ x : InfinitePath switch false, (if x.actions n = a then 0 else 1)
      ∂L.μ (always a) false = 0 := by
    rw [h]
    cases a <;> simp [always]
  have hm : Measurable fun x : InfinitePath switch false ↦
      if x.actions n = a then (0 : ℝ≥0∞) else 1 :=
    measurable_step n fun _ b _ ↦ if b = a then 0 else 1
  filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with x hx
  simpa using hx

-- The minimum from `false` is one: take the action `true`.
example : minExpectedReward L false reward {true} = 1 := by
  refine le_antisymm ((iInf_le _ (always true)).trans ?_) one_le_min
  have := L.isProbabilityMeasure (always true) false
  calc _ ≤ ∫⁻ _, 1 ∂L.μ (always true) false := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_actions true 0] with x hx
        have h1 : x.states 1 = true := by rw [states_succ, hx, Bool.or_true]
        have hk : sInf {k | x.states k ∈ ({true} : Set Bool)} ≤ 1 := Nat.sInf_le h1
        rw [cumulativeReward, ite_eq_left ⟨1, h1⟩]
        refine (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans ?_
        simp [reward, hx]
    _ = 1 := by simp

-- The maximum from `false` is infinite: take the action `false` forever.
example : maxExpectedReward L false reward {true} = ∞ := by
  refine top_unique (le_trans ?_ (le_iSup _ (always false)))
  have := L.isProbabilityMeasure (always false) false
  calc ∞ = ∫⁻ _, ∞ ∂L.μ (always false) false := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_all_iff.2 (ae_actions false)] with x hx
      have h (n : ℕ) : x.states n = false := by
        induction n with
        | zero => exact x.starts
        | succ n ih => rw [states_succ, ih, hx, Bool.false_or]
      rw [cumulativeReward, ite_eq_right (by simp [h])]

-- With no target state, every adversary fails to reach the target and the minimum is infinite.
example (s : Bool) : minExpectedReward L s reward ∅ = ∞ :=
  ((expectedReward_extremal L reward ∅).2.2 s).2 fun σ ↦ by simp

-- Every path law is the one constructed from the induced chain.
example (L' : PathLaw switch) : L' = L := pathLaw_unique L' L

end CSLibExtTest.Logics.Probabilistic.CumulativeReward
