/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyTrajectory

/-!
# Tests for the law of the infinite trajectory of a history-dependent policy

Two states and one action: from state `0` the next state is `0` or `1` with probability `1/2`, and
state `1` is absorbing. The policy takes the only action; the trajectory starts at state `0`.

* The first transition goes to state `1` with probability `1/2`, and so does the expectation of the
  indicator of `x₁ = 1`.
* The first two transitions go to `1` and then to `0` with probability `0`, as `1` is absorbing.
* Negative control for the initial state: the trajectory starts at state `1` with probability `0`.
* The probability of a history and an action at time `0`: the state `0` and the only action, with
  probability `1`.

One state and two actions, with a policy that depends on the history: it draws the first action
uniformly and then repeats the previous action.

* The first action is the first one with probability `1/2`.
* The first two actions are both the first one with probability `1/2`, and the first one then the
  second one with probability `0`.

Two states and two actions, with uniform transitions and the policy that takes the action named
by the current state, which is drawn after the state:

* the history `(x₀, a₀, x₁, a₁, x₂) = (0, 0, 1, 1, 0)` has probability `1/4`;
* the history `(0, 1, 0)`, whose first action is not the initial state, has probability `0`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicyTrajectoryTests

open MeasureTheory Finset
open Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy

/-- Two states and one action: from state `0` the next state is `0` or `1` with probability
`1/2`; state `1` is absorbing. -/
noncomputable def mdp : MDP (Fin 2) Unit ℝ where
  reward _ _ := 0
  prob x _ y := if x = 0 then 1 / 2 else if y = 1 then 1 else 0

theorem mdp_stochastic : mdp.Stochastic := by
  refine ⟨fun x _ y => ?_, fun x _ => ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [mdp]
  · fin_cases x <;> norm_num [mdp, Fin.sum_univ_two]

/-- The policy that takes the only action. -/
noncomputable def pol : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit)) where
  actionLaw _ _ := PMF.pure ()
  available_mass _ _ a ha := absurd (Set.mem_univ a) ha

lemma pol_toReal (t : ℕ) (h : History (Fin 2) Unit t) (a : Unit) :
    (pol.actionLaw t h a).toReal = 1 := by
  simp [pol]

lemma law_zero_toReal (s : Fin 2) :
    (law mdp mdp_stochastic pol 0 0 s).toReal = if s = 0 then 1 else 0 := by
  rw [law_toReal_apply]
  fin_cases s <;> simp [weight, factors, History.origin]

lemma law_one_toReal (s : Fin 2) (a : Unit) (y : Fin 2) :
    (law mdp mdp_stochastic pol 0 1 ((s, a, y) : Fin 2 × (Unit × Fin 2))).toReal =
      (if s = 0 then 1 else 0) * mdp.prob s a y := by
  rw [law_toReal_apply_succ, law_zero_toReal, pol_toReal, mul_one]
  rfl

-- The first transition goes to state `1` with probability `1/2`.
example : (trajectoryMeasure mdp mdp_stochastic pol 0
    {ω | History.ofTrajectory ω 1 = ((0 : Fin 2), (), (1 : Fin 2))}).toReal = 1 / 2 := by
  rw [trajectoryMeasure_ofTrajectory_eq, law_toReal_apply_succ, law_zero_toReal, pol_toReal]
  norm_num [mdp, History.last]

-- The expectation of the indicator of `x₁ = 1` is `1/2`.
example : ∫ ω, (if (History.ofTrajectory ω 1).2.2 = 1 then (1 : ℝ) else 0)
    ∂trajectoryMeasure mdp mdp_stochastic pol 0 = 1 / 2 := by
  rw [integral_comp_ofTrajectory mdp mdp_stochastic pol 0 1
    (fun h : History (Fin 2) Unit 1 => if h.2.2 = 1 then (1 : ℝ) else 0)]
  refine (Fintype.sum_equiv (Equiv.refl _) _
    (fun p : Fin 2 × (Unit × Fin 2) => (law mdp mdp_stochastic pol 0 1 p).toReal *
      (if p.2.2 = 1 then (1 : ℝ) else 0)) fun _ => rfl).trans ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.univ_unit, sum_singleton]
  rw [law_one_toReal 0 () 0, law_one_toReal 0 () 1, law_one_toReal 1 () 0, law_one_toReal 1 () 1]
  norm_num [mdp]

-- State `1` is absorbing: the first two transitions go to `1` and then to `0` with probability
-- `0`.
example : trajectoryMeasure mdp mdp_stochastic pol 0
    {ω | History.ofTrajectory ω 2 = (((0 : Fin 2), (), (1 : Fin 2)), (), (0 : Fin 2))} = 0 := by
  rw [trajectoryMeasure_ofTrajectory_eq]
  have h : (law mdp mdp_stochastic pol 0 2
      (((0 : Fin 2), (), (1 : Fin 2)), (), (0 : Fin 2))).toReal = 0 := by
    rw [law_toReal_apply_succ, law_toReal_apply_succ, law_zero_toReal, pol_toReal, pol_toReal]
    norm_num [mdp, History.last]
  exact ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (PMF.apply_ne_top _ _)

-- Negative control for the initial state: the trajectory starts at state `1` with probability
-- `0`.
example : trajectoryMeasure mdp mdp_stochastic pol 0 {ω | History.ofTrajectory ω 0 = 1} = 0 := by
  rw [trajectoryMeasure_ofTrajectory_eq]
  have h := law_zero_toReal 1
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false] at h
  exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (PMF.apply_ne_top _ _)

-- At time `0` the state is `0` and the action is the only one, with probability `1`.
example : trajectoryMeasure mdp mdp_stochastic pol 0
    {ω | History.ofTrajectory ω 0 = 0 ∧ (ω 0).2 = ()} = 1 := by
  rw [trajectoryMeasure_ofTrajectory_and]
  have h := law_zero_toReal 0
  simp only [ite_true] at h
  rw [show law mdp mdp_stochastic pol 0 0 0 = 1 from
    (ENNReal.toReal_eq_one_iff _).1 h]
  simp [pol]

/-! ### A history-dependent action law -/

/-- One state and two actions. -/
def mdp₂ : MDP Unit (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

theorem mdp₂_stochastic : mdp₂.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [mdp₂]⟩

/-- The uniform law on two actions. -/
noncomputable def half : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- The policy that draws the first action uniformly and then repeats the previous action. -/
noncomputable def repeatPol : HistoryPolicy (fun _ : Unit => (Set.univ : Set (Fin 2))) where
  actionLaw
    | 0, _ => half
    | _ + 1, h => PMF.pure h.2.1
  available_mass _ _ a ha := absurd (Set.mem_univ a) ha

lemma repeatPol_law_one :
    (law mdp₂ mdp₂_stochastic repeatPol () 1 ((), (0 : Fin 2), ())).toReal = 1 / 2 := by
  rw [law_toReal_apply_succ, law_toReal_apply]
  simp [weight, factors, History.origin, repeatPol, mdp₂, half]

-- The first action is the first one with probability `1/2`.
example : (trajectoryMeasure mdp₂ mdp₂_stochastic repeatPol ()
    {ω | History.ofTrajectory ω 0 = () ∧ (ω 0).2 = 0}).toReal = 1 / 2 := by
  rw [trajectoryMeasure_ofTrajectory_and, ENNReal.toReal_mul, law_toReal_apply]
  simp [weight, factors, History.origin, repeatPol, half]

-- The first two actions are both the first one with probability `1/2`.
example : (trajectoryMeasure mdp₂ mdp₂_stochastic repeatPol ()
    {ω | History.ofTrajectory ω 1 = ((), (0 : Fin 2), ()) ∧ (ω 1).2 = 0}).toReal = 1 / 2 := by
  rw [trajectoryMeasure_ofTrajectory_and, ENNReal.toReal_mul, repeatPol_law_one]
  simp [repeatPol]

-- The policy repeats the previous action: the first action then the second one has probability
-- `0`.
example : trajectoryMeasure mdp₂ mdp₂_stochastic repeatPol ()
    {ω | History.ofTrajectory ω 1 = ((), (0 : Fin 2), ()) ∧ (ω 1).2 = 1} = 0 := by
  rw [trajectoryMeasure_ofTrajectory_and]
  simp [repeatPol]

/-! ### A state-dependent action law -/

/-- Two states and two actions, with uniform transitions. -/
noncomputable def mdpU : MDP (Fin 2) (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

theorem mdpU_stochastic : mdpU.Stochastic := by
  refine ⟨fun _ _ _ => by norm_num [mdpU], fun _ _ => ?_⟩
  norm_num [mdpU, Fin.sum_univ_two]

/-- The policy that takes the action named by the current state. -/
noncomputable def statePol : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) where
  actionLaw t h := PMF.pure (History.last t h)
  available_mass _ _ a ha := absurd (Set.mem_univ a) ha

lemma statePol_law_zero : (law mdpU mdpU_stochastic statePol 0 0 0).toReal = 1 := by
  rw [law_toReal_apply]
  simp [weight, factors, History.origin]

-- The history `(0, 0, 1, 1, 0)` has probability `1/4`.
example : (trajectoryMeasure mdpU mdpU_stochastic statePol 0
    {ω | History.ofTrajectory ω 2 =
      (((0 : Fin 2), (0 : Fin 2), (1 : Fin 2)), (1 : Fin 2), (0 : Fin 2))}).toReal = 1 / 4 := by
  rw [trajectoryMeasure_ofTrajectory_eq, law_toReal_apply_succ, law_toReal_apply_succ,
    statePol_law_zero]
  norm_num [statePol, mdpU, History.last]

-- The history `(0, 1, 0)`, whose first action is not the initial state, has probability `0`.
example : trajectoryMeasure mdpU mdpU_stochastic statePol 0
    {ω | History.ofTrajectory ω 1 = ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2))} = 0 := by
  rw [trajectoryMeasure_ofTrajectory_eq]
  have h : (law mdpU mdpU_stochastic statePol 0 1
      ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2))).toReal = 0 := by
    rw [law_toReal_apply_succ, statePol_law_zero]
    norm_num [statePol, History.last]
  exact ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (PMF.apply_ne_top _ _)

end Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicyTrajectoryTests
