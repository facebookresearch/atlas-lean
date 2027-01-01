/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.ConcurrentEquilibriumPayoffs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# A one-round coordination game with absorbing outcomes

Both players act at the same time. Success requires two `true` actions; both players get reward
one at the success sink and zero elsewhere. Independent fair coins give each joint action mass
one quarter. If only one player chooses `true`, the other can change the long-run payoff from
zero to one by deviating. At the success sink every strategy profile is a Nash equilibrium.
-/

namespace CSLibExtTest.GameTheory.ConcurrentEquilibriumPayoffs

open Cslib.ConcurrentLimitAverageWanted MeasureTheory
open scoped ENNReal

/-- At `none` the players choose a Boolean each. The next state records their conjunction and
remains fixed forever; only `some true` pays one.

Sources: test game constructed here for the concurrent model of Ummels and Wojtczak,
arXiv:1109.6220v1, §2, pp. 4–6. -/
private def game : ConcurrentGame Bool (Option Bool) Bool where
  actions _ _ := Finset.univ
  actions_nonempty _ _ := Finset.univ_nonempty
  trans s a := some (s.getD (a false && a true))
  reward _ s := if s = some true then 1 else 0

/-- The behavioral strategy playing `f h` with probability one after history `h`.

Sources: test strategy constructed here using Ummels and Wojtczak, §2, p. 5. -/
private def force (i : Bool) (f : History Bool (Option Bool) Bool → Bool) :
    Strategy Bool (Option Bool) Bool game i where
  prob h a := if a = f h then 1 else 0
  nonneg _ _ := by split <;> norm_num
  support _ a ha := (ha (Finset.mem_univ a)).elim
  total _ := by simp

/-- Both actions have probability one half after every history.

Sources: test strategy constructed here using Ummels and Wojtczak, §2, p. 5. -/
private noncomputable def fair (i : Bool) : Strategy Bool (Option Bool) Bool game i where
  prob _ _ := 1 / 2
  nonneg _ _ := by norm_num
  support _ a ha := (ha (Finset.mem_univ a)).elim
  total _ := by norm_num [Fintype.sum_bool]

example (i : Bool) : (fair i).IsStationary := fun _ => rfl

example (i : Bool) : ¬ IsPureStrategy game i (fair i) := by
  intro h
  obtain ⟨a, _, ha, _⟩ := h ([], none)
  norm_num [fair] at ha

example : ¬ (force false fun h => !h.1.isEmpty).IsStationary := by
  intro h
  have h' := congrFun (h ([(none, fun _ => false)], none)) true
  norm_num [force] at h'

/-- A trajectory used only to supply the length-zero past starting at `none`.

Sources: test input constructed here for the step encoding of Ummels and Wojtczak, §2, pp. 5–6. -/
private def start : (n : ℕ) → StepSpace Bool (Option Bool) Bool n
  | 0 => none
  | _ + 1 => (fun _ => false, some false)

example : stepWeight game fair (Preorder.frestrictLe 0 start) (fun _ => true, some true) =
    (1 / 4 : ℝ≥0∞) := by
  rw [stepWeight_eq_prod_mul_transition]
  change (∏ _i : Bool, ENNReal.ofReal (1 / 2)) * (PMF.pure (some true)) (some true) = _
  rw [Fintype.prod_bool, PMF.pure_apply_self, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

example : stepWeight game fair (Preorder.frestrictLe 0 start) (fun _ => true, some false) = 0 := by
  rw [stepWeight_eq_prod_mul_transition]
  change _ * (PMF.pure (some true)) (some false) = 0
  simp [PMF.pure_apply]

example (i : Bool) : expectedStageReward game fair none i 0 = 0 := by
  rw [expectedStageReward_zero]
  norm_num [game]

private theorem terminal (b : Bool) : IsTerminal game (some b) := fun _ _ => rfl

/-- For every behavioral profile the first move settles the outcome, so its expected reward
at time one is the expected long-run payoff. This includes the independent fair profile. -/
example (σ : ∀ i, Strategy Bool (Option Bool) Bool game i) (i : Bool) :
    expectedPayoff game σ none i = expectedStageReward game σ none i 1 := by
  apply expectedPayoff_eq_expectedStageReward_of_ae_terminal
  filter_upwards [ae_play_of_inducedMeasure game σ none] with x hx
  have ht := (hx.2.1 0).2.symm
  rw [hx.1] at ht
  rw [ht]
  exact terminal _

private theorem payoff_forced (b : Bool → Bool) (i : Bool) :
    expectedPayoff game (fun j => force j fun _ => b j) none i =
      (if b false && b true then 1 else 0 : ℝ) := by
  unfold expectedPayoff
  calc
    _ = ∫ _x, (if b false && b true then 1 else 0 : ℝ)
        ∂inducedMeasure game (fun j => force j fun _ => b j) none := by
      apply integral_congr_ae
      filter_upwards [ae_play_of_inducedMeasure game (fun j => force j fun _ => b j) none]
        with x hx
      have ha : (x 1).1 = b := by
        funext j
        by_contra hne
        have hp := hx.2.2 0 j
        simp [force, hne] at hp
      have hs : trajStates x 1 = some (b false && b true) := by
        have ht : trajStates x 1 = game.trans (trajStates x 0) ((x 1).1) := (hx.2.1 0).2.symm
        rw [hx.1, ha] at ht
        exact ht
      rw [limitAveragePayoff_of_terminal game i hx.2.1 1 (hs.symm ▸ terminal _), hs]
      cases b false && b true <;> simp [game]
    _ = _ := by simp

/-- The losing profile has a unilateral gain of one, larger than `1/2`. -/
example : ¬ IsEpsilonNash game (1 / 2) (fun i => force i fun _ => i) none := by
  intro h
  have hu : Function.update (fun i => force i fun _ => i) false (force false fun _ => true) =
      (fun i => force i fun _ => true) := by
    funext j
    cases j <;> simp [Function.update]
  have hg := h false (force false fun _ => true)
  rw [hu, payoff_forced (fun _ => true), payoff_forced (fun j => j)] at hg
  norm_num at hg

/-- The vector with both coordinates equal to one is attainable even with randomized play. -/
example : (fun _ : Bool => (1 : ℝ)) ∈ nashPayoffVectors game (some true) := by
  refine ⟨fair, ?_, ?_⟩
  · intro i τ
    rw [expectedPayoff_of_terminal game _ (terminal true),
      expectedPayoff_of_terminal game _ (terminal true)]
  · funext i
    rw [expectedPayoff_of_terminal game _ (terminal true)]
    norm_num [game]

end CSLibExtTest.GameTheory.ConcurrentEquilibriumPayoffs
