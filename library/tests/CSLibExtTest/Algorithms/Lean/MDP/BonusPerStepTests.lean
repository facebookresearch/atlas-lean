/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BonusPerStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for a bonus at every step

* One state that ends with probability `1/2` at each step, `γ = 1/2`: the discounted length is
  `4/3`, and a bonus `c` adds `4c/3` to the value.
* `γ = 0`: the discounted length is `1`.
* The corridor with `n = 3` and `γ = 1/2`, where the threshold is `1`: with the bonus `1/2` going
  forward is worth `9/8` and waiting `1`, and the optimal policies are those that always go
  forward; with the bonus `2` going forward is worth `15/4` and waiting `4`, and the optimal
  policies are those that wait at the last state.
* Giving up in the corridor with `n = 3` and `γ = 1/2`: with the penalty `1` walking is worth
  `-3/2` and giving up `-1`; with the penalty `1/10` walking is worth `3/40` and giving up
  `-1/10`.
* A process without end: the discounted length is `1/(1 - γ)` and the bonus changes no difference
  of values.

Every hypothesis of the statements is proved.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.BonusPerStep

namespace CSLibExtTest.Algorithms.Lean.MDP.BonusPerStep

/-! ### One state -/

/-- One state, one action, reward `0`, and the episode ends with probability `1/2`. -/
noncomputable def halfEnd : MDP (Fin 1) (Fin 1) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1 / 2

/-- The process with one state is substochastic. -/
theorem halfEnd_substochastic : halfEnd.Substochastic :=
  ⟨fun _ _ _ => by norm_num [halfEnd], fun _ _ => by norm_num [halfEnd]⟩

/-- **One state.** The discounted length is `4/3`, and the value with the bonus `c` is `4c/3`. -/
theorem one_state (c : ℝ) (π : Option (Fin 1) → Fin 1) :
    discountedLength halfEnd halfEnd_substochastic (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        π (some 0) = 4 / 3 ∧
      policyValue (withEnd (addBonus halfEnd c)) (1 / 2)
          (withEnd_stochastic halfEnd_substochastic) (by norm_num) (by norm_num) π (some 0) =
        4 * c / 3 := by
  -- the discounted length solves its equation
  have hL : discountedLength halfEnd halfEnd_substochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) π = fun o => o.elim 0 fun _ => 4 / 3 := by
    refine (eq_policyValue_of_policyBellman_eq _ (by norm_num) (by norm_num) π ?_).symm
    funext o
    rcases o with _ | s
    · simp [policyBellman, qValue, Fintype.sum_option, withEnd]
    · rw [Subsingleton.elim s 0]
      simp [policyBellman, qValue, Fintype.sum_option, withEnd, unitReward, halfEnd]
      norm_num
  -- without the bonus the value is `0`
  have h0 : policyValue (withEnd halfEnd) (1 / 2) (withEnd_stochastic halfEnd_substochastic)
      (by norm_num) (by norm_num) π = 0 := by
    refine (eq_policyValue_of_policyBellman_eq _ (by norm_num) (by norm_num) π ?_).symm
    funext o
    rcases o with _ | s
    · simp [policyBellman, qValue, withEnd]
    · simp [policyBellman, qValue, withEnd, halfEnd]
  have hd := (value_with_bonus halfEnd halfEnd_substochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) c π).1
  refine ⟨by rw [hL]; rfl, ?_⟩
  rw [hd, h0, hL]
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Option.elim, zero_add]
  ring

/-! ### No discount -/

/-- **`γ = 0`.** The discounted length is `1` at every nonterminal state. -/
theorem gamma_zero {S A : Type*} [Fintype S] (M : MDP S A ℝ) (hM : M.Substochastic)
    (π : Option S → A) (s : S) :
    discountedLength M hM le_rfl zero_lt_one π (some s) = 1 := by
  obtain ⟨-, -, h, -⟩ := value_with_bonus M hM le_rfl zero_lt_one 0 π
  have := h s
  norm_num at this
  linarith [this.1, this.2]

/-! ### The corridor -/

/-- **The corridor below the threshold.** With `n = 3`, `γ = 1/2` and the bonus `1/2`, going
forward is worth `9/8` and waiting `1` at the start, and the optimal policies always go
forward. -/
theorem corridor_small_bonus :
    policyValue (withEnd (addBonus (waitCorridor 3) (1 / 2))) (1 / 2)
        (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 0) (some 0) = 9 / 8 ∧
      policyValue (withEnd (addBonus (waitCorridor 3) (1 / 2))) (1 / 2)
        (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 1) (some 0) = 1 ∧
      ∀ π : Option (Fin 3) → Fin 2,
        (policyValue (withEnd (addBonus (waitCorridor 3) (1 / 2))) (1 / 2)
            (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num) π =
          optimalValue (withEnd (addBonus (waitCorridor 3) (1 / 2))) (1 / 2)
            (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num) ↔
        ∀ k, π (some k) = 0) := by
  obtain ⟨hgo, hwait, hsmall, -, -⟩ := corridor_bonus (n := 3) (γ := 1 / 2) (by norm_num)
    (by norm_num) (1 / 2)
  refine ⟨?_, ?_, hsmall (by norm_num)⟩
  · rw [hgo 0]
    simp [sum_range_succ]
    norm_num
  · rw [hwait 0]
    norm_num

/-- **The corridor above the threshold.** With `n = 3`, `γ = 1/2` and the bonus `2`, going forward
is worth `15/4` and waiting `4` at the start, and the optimal policies are those that wait at the
last state; they never end. -/
theorem corridor_large_bonus :
    policyValue (withEnd (addBonus (waitCorridor 3) 2)) (1 / 2)
        (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 0) (some 0) = 15 / 4 ∧
      policyValue (withEnd (addBonus (waitCorridor 3) 2)) (1 / 2)
        (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 1) (some 0) = 4 ∧
      ∀ π : Option (Fin 3) → Fin 2,
        (policyValue (withEnd (addBonus (waitCorridor 3) 2)) (1 / 2)
            (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num) π =
          optimalValue (withEnd (addBonus (waitCorridor 3) 2)) (1 / 2)
            (withEnd_stochastic (waitCorridor_substochastic 3)) (by norm_num) (by norm_num) ↔
        π (some 2) = 1) := by
  obtain ⟨hgo, hwait, -, hlarge, -⟩ := corridor_bonus (n := 3) (γ := 1 / 2) (by norm_num)
    (by norm_num) 2
  refine ⟨?_, ?_, fun π => ?_⟩
  · rw [hgo 0]
    simp [sum_range_succ]
    norm_num
  · rw [hwait 0]
    norm_num
  · rw [(hlarge (by norm_num) π).1]
    constructor
    · intro h
      exact h 2 rfl
    · intro h k hk
      have : k = 2 := Fin.ext (by simp at hk ⊢; omega)
      rw [this]
      exact h

/-! ### Giving up -/

/-- **Giving up.** In the corridor with `n = 3` and `γ = 1/2`, with the penalty `1` walking is
worth `-3/2` and giving up `-1`, so giving up is better; with the penalty `1/10` walking is worth
`3/40` and giving up `-1/10`, so walking is better. -/
theorem give_up :
    policyValue (withEnd (addBonus (quitCorridor 3) (-1))) (1 / 2)
        (withEnd_stochastic (quitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 0) (some 0) = -3 / 2 ∧
      policyValue (withEnd (addBonus (quitCorridor 3) (-1))) (1 / 2)
        (withEnd_stochastic (quitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 1) (some 0) = -1 ∧
      policyValue (withEnd (addBonus (quitCorridor 3) (-(1 / 10)))) (1 / 2)
        (withEnd_stochastic (quitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 0) (some 0) = 3 / 40 ∧
      policyValue (withEnd (addBonus (quitCorridor 3) (-(1 / 10)))) (1 / 2)
        (withEnd_stochastic (quitCorridor_substochastic 3)) (by norm_num) (by norm_num)
        (fun _ => 1) (some 0) = -(1 / 10) := by
  obtain ⟨h1, h2, -⟩ := corridor_give_up (n := 3) (γ := 1 / 2) (by norm_num) (by norm_num) 1
  obtain ⟨h3, h4, -⟩ := corridor_give_up (n := 3) (γ := 1 / 2) (by norm_num) (by norm_num)
    (1 / 10)
  refine ⟨?_, h2 0, ?_, h4 0⟩
  · rw [h1 0]
    simp [sum_range_succ]
    norm_num
  · rw [h3 0]
    simp [sum_range_succ]
    norm_num

/-! ### A process without end -/

/-- One state that never ends, with the rewards `0` and `1` for the two actions. -/
noncomputable def noEnd : MDP (Fin 1) (Fin 2) ℝ where
  reward _ a := a
  prob _ _ _ := 1

/-- The process without end is substochastic. -/
theorem noEnd_substochastic : noEnd.Substochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [noEnd]⟩

/-- **A process without end.** The discounted length is `1/(1 - γ)` for every policy, and the bonus
changes no difference of values. -/
theorem no_end {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) (π π' : Option (Fin 1) → Fin 2) :
    discountedLength noEnd noEnd_substochastic hγ0 hγ1 π (some 0) = 1 / (1 - γ) ∧
      policyValue (withEnd (addBonus noEnd c)) γ (withEnd_stochastic noEnd_substochastic) hγ0
          hγ1 π (some 0) -
        policyValue (withEnd (addBonus noEnd c)) γ (withEnd_stochastic noEnd_substochastic) hγ0
          hγ1 π' (some 0) =
      policyValue (withEnd noEnd) γ (withEnd_stochastic noEnd_substochastic) hγ0 hγ1 π
          (some 0) -
        policyValue (withEnd noEnd) γ (withEnd_stochastic noEnd_substochastic) hγ0 hγ1 π'
          (some 0) := by
  obtain ⟨-, -, -, hfull, hcomp⟩ := value_with_bonus noEnd noEnd_substochastic hγ0 hγ1 c π
  exact ⟨hfull (fun _ => by simp [noEnd]) 0, hcomp (fun _ _ => by simp [noEnd]) π' 0⟩

end CSLibExtTest.Algorithms.Lean.MDP.BonusPerStep
