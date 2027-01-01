/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PartiallyObservableBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for the value bounds of partially observable processes

* When the observation is the next state, the optimal action values `Q*` solve the equation of
  the fast informed bound, so, by uniqueness, `Q_F = Q*`.
* A guessing game: two states, two actions "guess state `i`" with reward `1` for a correct
  guess, a new uniform state at each step, and an observation of the new state that is correct
  with probability `3/4`; `γ = 1/2` and uniform weights. The four bounds are
  `1 < 5/4 < 3/2 < 2`: blind policies earn `1`, the fast informed bound is `5/4`, the QMDP bound
  `3/2` and the value with observed states `2`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.PartiallyObservableBounds

/-! ### Observing the next state -/

/-- **An observed state.** When the observation is the next state, `Q*` solves the equation of
the fast informed bound. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (M : POMDP S A S ℝ) (hM : M.Stochastic) (hobs : ∀ a y o, M.obs a y o = if o = y then 1 else 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) (a : A) :
    optimalQ M.toMDP γ hM.1 hγ0 hγ1 (s, a) = M.reward s a + γ * ∑ o, univ.sup' univ_nonempty
      (fun a' => ∑ y, M.prob s a y * M.obs a y o * optimalQ M.toMDP γ hM.1 hγ0 hγ1 (y, a')) := by
  conv_lhs => rw [← qBellman_optimalQ hM.1 hγ0 hγ1, qBellman_apply]
  set Q := optimalQ M.toMDP γ hM.1 hγ0 hγ1
  congr 2
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [hobs, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ,
    ite_true]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun a' _ => ?_)
  · obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' univ_nonempty fun b => Q (o, b)
    rw [ha']
    exact Finset.le_sup' (fun b => M.prob s a o * Q (o, b)) (mem_univ a')
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b => Q (o, b)) (mem_univ a'))
      (hM.1.1 s a o)

/-! ### A guessing game -/

/-- Two states, two guesses, a uniform new state at each step, and an observation of the new
state that is correct with probability `3/4`. -/
noncomputable def game : POMDP (Fin 2) (Fin 2) (Fin 2) ℝ where
  reward s a := if s = a then 1 else 0
  prob _ _ _ := 1 / 2
  obs _ y o := if o = y then 3 / 4 else 1 / 4

theorem game_stochastic : game.Stochastic :=
  ⟨⟨fun _ _ _ => by norm_num [game], fun _ _ => by norm_num [game, Fin.sum_univ_two]⟩,
    fun _ _ _ => by simp only [game]; split_ifs <;> norm_num,
    fun _ y => by fin_cases y <;> norm_num [game, Fin.sum_univ_two]⟩

-- A maximum over two actions.
theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (max_le (Finset.le_sup' f (mem_univ 0))
    (Finset.le_sup' f (mem_univ 1)))
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **The four bounds of the guessing game.** With uniform weights and `γ = 1/2`: blind policies
earn `1`, every policy earns at most the fast informed bound `5/4`, the QMDP bound is `3/2` and
the value with observed states is `2`. -/
example :
    let b : Fin 2 → ℝ := fun _ => 1 / 2
    let hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
    univ.sup' univ_nonempty (fun a => ∑ s, b s *
        policyValue game.toMDP (1 / 2) game_stochastic.1 hγ0 hγ1 (fun _ => a) s) = 1 ∧
      (1 : ℝ) ≤ ⨆ π : ObsPolicy (Fin 2) (Fin 2), game.discountedValue b π (1 / 2) ∧
      (⨆ π : ObsPolicy (Fin 2) (Fin 2), game.discountedValue b π (1 / 2)) ≤ 5 / 4 ∧
      univ.sup' univ_nonempty
          (fun a => ∑ s, b s * optimalQ game.toMDP (1 / 2) game_stochastic.1 hγ0 hγ1 (s, a)) =
        3 / 2 ∧
      ∑ s, b s * optimalValue game.toMDP (1 / 2) game_stochastic.1 hγ0 hγ1 s = 2 := by
  intro b hγ0 hγ1
  have hM := game_stochastic
  -- the values with observed states
  have hV : optimalValue game.toMDP (1 / 2) hM.1 hγ0 hγ1 = fun _ => 2 := by
    refine (eq_optimalValue_of_bellman_eq hM.1 hγ0 hγ1 (funext fun s => ?_)).symm
    simp only [bellman, qValue, sup'_fin_two]
    fin_cases s <;> norm_num [game, Fin.sum_univ_two]
  have hQ : optimalQ game.toMDP (1 / 2) hM.1 hγ0 hγ1 =
      fun p => (if p.1 = p.2 then 1 else 0) + 1 := by
    refine (eq_optimalQ_of_qBellman_eq hM.1 hγ0 hγ1 (funext fun p => ?_)).symm
    obtain ⟨s, a⟩ := p
    rw [qBellman_apply]
    simp only [sup'_fin_two]
    fin_cases s <;> fin_cases a <;> norm_num [game, Fin.sum_univ_two]
  have hVa : ∀ a : Fin 2, policyValue game.toMDP (1 / 2) hM.1 hγ0 hγ1 (fun _ => a) =
      fun s => (if s = a then 1 else 0) + 1 / 2 := by
    intro a
    refine (eq_policyValue_of_policyBellman_eq hM.1 hγ0 hγ1 _ (funext fun s => ?_)).symm
    simp only [policyBellman, qValue]
    fin_cases s <;> fin_cases a <;> norm_num [game, Fin.sum_univ_two]
  -- the fast informed bound
  set QF : Fin 2 × Fin 2 → ℝ := fun p => (if p.1 = p.2 then 1 else 0) + 3 / 4
  have hQF : ∀ s a, QF (s, a) = game.reward s a + 1 / 2 * ∑ o, univ.sup' univ_nonempty
      (fun a' => ∑ y, game.prob s a y * game.obs a y o * QF (y, a')) := by
    intro s a
    simp only [sup'_fin_two, Fin.sum_univ_two, QF]
    fin_cases s <;> fin_cases a <;> norm_num [game]
  obtain ⟨-, hchain⟩ := POMDP.discountedValue_bounds hM hγ0 hγ1
  obtain ⟨-, -, h1, h2, -, -⟩ := hchain QF hQF b fun _ => by norm_num
  have hblind : univ.sup' univ_nonempty (fun a => ∑ s, b s *
      policyValue game.toMDP (1 / 2) hM.1 hγ0 hγ1 (fun _ => a) s) = 1 := by
    simp only [hVa, sup'_fin_two, Fin.sum_univ_two, b]
    norm_num
  have hfib : univ.sup' univ_nonempty (fun a => ∑ s, b s * QF (s, a)) = 5 / 4 := by
    simp only [sup'_fin_two, Fin.sum_univ_two, b, QF]
    norm_num
  refine ⟨hblind, hblind.symm.le.trans h1, h2.trans hfib.le, ?_, ?_⟩
  · simp only [hQ, sup'_fin_two, Fin.sum_univ_two, b]
    norm_num
  · simp only [hV, Fin.sum_univ_two, b]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.PartiallyObservableBounds
