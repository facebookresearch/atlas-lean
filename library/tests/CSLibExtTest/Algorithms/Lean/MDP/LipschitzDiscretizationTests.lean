/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.LipschitzDiscretization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.LipschitzDiscretization` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.LipschitzDiscretization

open Cslib.Algorithms.Lean.MarkovDecision Finset

/-! ### Points that stay where they are: the Lipschitz constant is attained -/

section Stay

variable {S : Type} [Fintype S] [DecidableEq S] (x : S → ℝ) (Lr : ℝ)

-- Every point stays where it is and pays `L_r` times its position.
private def stayMDP : MDP S Unit ℝ := ⟨fun s _ => Lr * x s, fun s _ y => if y = s then 1 else 0⟩

private theorem stayMDP_stochastic : (stayMDP x Lr).Stochastic :=
  ⟨fun s _ y => by simp only [stayMDP]; split_ifs <;> norm_num, fun s _ => by simp [stayMDP]⟩

-- Test section: with `d(s, s') = |x s - x s'|`, the hypotheses hold with `L_p = 1`, and the
-- optimal value `V*(s) = L_r x(s) / (1 - γ)` is exactly `L_r / (1 - γ L_p)`-Lipschitz.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hLr : 0 ≤ Lr) (s s' : S) :
    |optimalValue (stayMDP x Lr) γ (stayMDP_stochastic x Lr) hγ0 hγ1 s -
        optimalValue (stayMDP x Lr) γ (stayMDP_stochastic x Lr) hγ0 hγ1 s'| =
      Lr / (1 - γ * 1) * |x s - x s'| ∧
    |optimalValue (stayMDP x Lr) γ (stayMDP_stochastic x Lr) hγ0 hγ1 s -
        optimalValue (stayMDP x Lr) γ (stayMDP_stochastic x Lr) hγ0 hγ1 s'| ≤
      Lr / (1 - γ * 1) * |x s - x s'| := by
  have h1 : 0 < 1 - γ := by linarith
  have hV : optimalValue (stayMDP x Lr) γ (stayMDP_stochastic x Lr) hγ0 hγ1 =
      fun s => Lr * x s / (1 - γ) := by
    refine (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun s => ?_)).symm
    simp only [bellman, qValue, stayMDP, univ_unique, sup'_singleton, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    field_simp
    ring
  have hr : ∀ s s' (a : Unit), |(stayMDP x Lr).reward s a - (stayMDP x Lr).reward s' a| ≤
      Lr * |x s - x s'| := fun s s' a => by
    simp only [stayMDP, ← mul_sub, abs_mul, abs_of_nonneg hLr, le_refl]
  have hp : ∀ s s' (a : Unit) (f : S → ℝ), (∀ y z, |f y - f z| ≤ |x y - x z|) →
      |∑ y, ((stayMDP x Lr).prob s a y - (stayMDP x Lr).prob s' a y) * f y| ≤
        1 * |x s - x s'| := fun s s' a f hf => by
    simp only [stayMDP, mul_sub_right_distrib, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    simpa using hf s s'
  refine ⟨?_, (lipschitz_optimalValue (stayMDP_stochastic x Lr) hγ0 hγ1 hr hp hLr
    (by linarith)).2 s s'⟩
  rw [hV, mul_one, div_sub_div_same, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hLr,
    abs_of_pos h1]
  ring

end Stay

/-! ### Two points sent to one: the discretization bound is attained -/

section Collapse

variable (Lr h : ℝ)

-- Both states move to state `1`; state `0` sits at position `0` and pays `0`, state `1` sits
-- at position `h` and pays `L_r h`.
private def collapseMDP : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ => if s = 1 then Lr * h else 0, fun _ _ y => if y = 1 then 1 else 0⟩

private theorem collapseMDP_stochastic : (collapseMDP Lr h).Stochastic :=
  ⟨fun _ _ y => by simp only [collapseMDP]; split_ifs <;> norm_num,
    fun _ _ => by simp [collapseMDP]⟩

-- The positions of the two states.
private def pos : Fin 2 → ℝ := ![0, h]

-- Test section: with `φ ≡ 0`, the discretized value is `W ≡ 0`, and the error at state `1` is
-- exactly `h L_r / ((1 - γ)(1 - γ L_p))` with `L_p = 0`.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hLr : 0 ≤ Lr) (hh : 0 ≤ h) :
    ∃ W : Fin 2 → ℝ, bellman (collapseMDP Lr h) γ W ∘ (fun _ => 0) = W ∧ W = 0 ∧
      |optimalValue (collapseMDP Lr h) γ (collapseMDP_stochastic Lr h) hγ0 hγ1 1 - W 1| =
        h * Lr / ((1 - γ) * (1 - γ * 0)) ∧
      |optimalValue (collapseMDP Lr h) γ (collapseMDP_stochastic Lr h) hγ0 hγ1 1 - W 1| ≤
        h * Lr / ((1 - γ) * (1 - γ * 0)) := by
  have h1 : 0 < 1 - γ := by linarith
  obtain ⟨W, hW, huniq, -, -, hlip, -⟩ :=
    discretization (collapseMDP_stochastic Lr h) hγ0 hγ1 (fun _ => (0 : Fin 2))
  have hW0 : W = 0 := (huniq 0 (funext fun s => by
    simp [bellman, qValue, collapseMDP])).symm
  have hV1 : optimalValue (collapseMDP Lr h) γ (collapseMDP_stochastic Lr h) hγ0 hγ1 1 =
      Lr * h / (1 - γ) := by
    have hV : optimalValue (collapseMDP Lr h) γ (collapseMDP_stochastic Lr h) hγ0 hγ1 =
        ![γ * (Lr * h) / (1 - γ), Lr * h / (1 - γ)] := by
      refine (eq_optimalValue_of_bellman_eq _ hγ0 hγ1 (funext fun s => ?_)).symm
      fin_cases s
      · simp [bellman, qValue, collapseMDP]
        field_simp
      · simp [bellman, qValue, collapseMDP]
        field_simp
        ring
    rw [hV]
    rfl
  have hr : ∀ s s' (a : Unit), |(collapseMDP Lr h).reward s a - (collapseMDP Lr h).reward s' a| ≤
      Lr * |pos h s - pos h s'| := fun s s' a => by
    fin_cases s <;> fin_cases s' <;>
      simp [collapseMDP, pos, abs_mul, abs_of_nonneg hLr, abs_of_nonneg hh]
  have hp : ∀ s s' (a : Unit) (f : Fin 2 → ℝ), (∀ y z, |f y - f z| ≤ |pos h y - pos h z|) →
      |∑ y, ((collapseMDP Lr h).prob s a y - (collapseMDP Lr h).prob s' a y) * f y| ≤
        0 * |pos h s - pos h s'| := fun s s' a f _ => by
    simp [collapseMDP]
  have hφ : ∀ s, |pos h s - pos h ((fun _ => (0 : Fin 2)) s)| ≤ h := fun s => by
    fin_cases s <;> simp [pos, abs_of_nonneg hh, hh]
  have hbound := (hlip (fun s s' => |pos h s - pos h s'|) Lr 0 h hr hp hLr (by simp)
    hφ).1 1
  refine ⟨W, hW, hW0, ?_, hbound⟩
  rw [hW0, hV1, Pi.zero_apply, show Lr * h / (1 - γ) - 0 = Lr * h / (1 - γ) by ring,
    abs_of_nonneg (div_nonneg (mul_nonneg hLr hh) h1.le)]
  ring

end Collapse

/-! ### The identity map -/

-- Test section: with `φ` the identity, the fixed point is the optimal value, and a policy greedy
-- for it is optimal: `policyValue_greedy`.
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue M γ hM hγ0 hγ1 (greedy M γ (optimalValue M γ hM hγ0 hγ1)) =
      optimalValue M γ hM hγ0 hγ1 := by
  obtain ⟨W, -, huniq, -, hgreedy, -, -⟩ := discretization hM hγ0 hγ1 id
  have hW : optimalValue M γ hM hγ0 hγ1 = W :=
    huniq _ (by rw [Function.comp_id]; exact bellman_optimalValue hM hγ0 hγ1)
  have h := hgreedy (greedy M γ (optimalValue M γ hM hγ0 hγ1)) (by
    rw [← hW]; exact policyBellman_greedy _)
  simp only [Function.comp_id, dist_self, mul_zero, zero_div] at h
  exact (dist_le_zero.1 h).symm

end CSLibExtTest.Algorithms.Lean.MDP.LipschitzDiscretization
