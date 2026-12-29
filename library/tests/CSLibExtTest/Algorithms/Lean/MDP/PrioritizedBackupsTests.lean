/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PrioritizedBackups
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for prioritized backups

* One state with reward `1` and `γ = 1/2`, from `V₀ = 0`: `TV = 1 + V/2`, `V* = 2` and
  `V_k = 2 - 2/2^k`. The stopping test and the rate are equalities at `k = 2`, and shifting the
  start `V = 5` gives `V*` itself.
* Two states with rewards `1` and `3` and `γ = 0`, from `V₀ = 0`: the largest residual is at the
  second state, then at the first; after one backup the total error is `1`, at most
  `(1 - 1/2) · 4 = 2`, and after two backups the values are optimal.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.PrioritizedBackups

open Cslib.Algorithms.Lean.MarkovDecision Finset

/-! ### One state -/

-- One state, one action, reward `1`.
private def M₁ : MDP Unit Unit ℝ := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ 1⟩

private theorem hM₁ : M₁.Stochastic := ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [M₁]⟩

private theorem bellman₁ (V : Unit → ℝ) : bellman M₁ (1 / 2) V = fun _ ↦ 1 + V () / 2 := by
  funext u
  simp [bellman, qValue, M₁]
  ring

private theorem optimal₁ :
    optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) = fun _ ↦ 2 :=
  (eq_optimalValue_of_bellman_eq hM₁ (by norm_num) (by norm_num)
    (by rw [bellman₁]; funext u; norm_num)).symm

private theorem backups₁ (k : ℕ) :
    backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) k () = 2 - 2 / 2 ^ k := by
  induction k with
  | zero => simp [backups]
  | succ k ih =>
    simp only [backups, Function.update_apply, ↓reduceIte, bellman₁, ih]
    rw [pow_succ]
    field_simp
    ring

private theorem largest₁ : IsLargestResidual M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) :=
  fun _ _ ↦ le_rfl

-- Shifting `V = 5` down by `(3/2) / (1 - γ)` gives `V* = 2`, equal to its Bellman update.
example : (fun _ ↦ (5 : ℝ) - 3 / 2 / (1 - 1 / 2)) ≤
    bellman M₁ (1 / 2) (fun _ ↦ (5 : ℝ) - 3 / 2 / (1 - 1 / 2)) :=
  (backups_mono hM₁ (by norm_num) (by norm_num)).1 (fun _ ↦ 5) (3 / 2)
    (fun _ ↦ by rw [bellman₁]; norm_num)

-- From `V₀ = 0 ≤ T V₀`, the values stay below `V* = 2`.
example (k : ℕ) : backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) k () ≤ 2 := by
  have h := ((backups_mono (γ := 1 / 2) hM₁ (by norm_num) (by norm_num)).2 (fun _ ↦ 0) (fun _ ↦ ())
    (fun _ ↦ by rw [bellman₁]; norm_num) k).2.2 ()
  rwa [optimal₁] at h

-- The stopping test at `k = 2`: the error `2 - 3/2` is at most the residual `1 + 3/4 - 3/2` over
-- `1 - 1/2`, and both are `1/2`.
example : optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) () -
      backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2 () ≤
      (bellman M₁ (1 / 2) (backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2) () -
        backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2 ()) / (1 - 1 / 2) ∧
    optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) () -
      backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2 () = 1 / 2 ∧
    (bellman M₁ (1 / 2) (backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2) () -
      backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2 ()) / (1 - 1 / 2) = 1 / 2 := by
  refine ⟨(optimalValue_sub_le hM₁ (by norm_num) (by norm_num)).2 _ _ largest₁ 2 (), ?_, ?_⟩
  · rw [optimal₁, backups₁]; norm_num
  · rw [bellman₁, backups₁]; norm_num

-- The rate at `k = 2`: the total error `2 - 3/2` is at most `(1 - 1/2)^2 · 2`, and both are `1/2`.
example : ∑ s, (optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) s -
      backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2 s) ≤
      (1 - (1 - 1 / 2) / Fintype.card Unit) ^ 2 *
        ∑ s, (optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) s - 0) ∧
    ∑ s, (optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) s -
      backups M₁ (1 / 2) (fun _ ↦ 0) (fun _ ↦ ()) 2 s) = 1 / 2 ∧
    (1 - (1 - 1 / 2) / Fintype.card Unit) ^ 2 *
        ∑ s, (optimalValue M₁ (1 / 2) hM₁ (by norm_num) (by norm_num) s - 0) = (1 / 2 : ℝ) := by
  refine ⟨(sum_optimalValue_sub_backups_le hM₁ (by norm_num) (by norm_num) largest₁).1 2, ?_, ?_⟩
  · simp only [optimal₁, univ_unique, sum_singleton]
    rw [show (default : Unit) = () from rfl, backups₁]; norm_num
  · simp only [optimal₁, univ_unique, sum_singleton, Fintype.card_unit]; norm_num

/-! ### Two states with `γ = 0` -/

-- Two states, one action, rewards `1` and `3`, transitions `1/2` to each state.
private noncomputable def M₂ : MDP (Fin 2) Unit ℝ := ⟨fun s _ ↦ ![1, 3] s, fun _ _ _ ↦ 1 / 2⟩

private theorem hM₂ : M₂.Stochastic :=
  ⟨fun _ _ _ ↦ by norm_num [M₂], fun _ _ ↦ by norm_num [M₂, Fin.sum_univ_two]⟩

private theorem bellman₂ (V : Fin 2 → ℝ) : bellman M₂ 0 V = fun s ↦ ![1, 3] s := by
  funext s
  simp [bellman, qValue, M₂]

private theorem optimal₂ : optimalValue M₂ 0 hM₂ le_rfl (by norm_num) = fun s ↦ ![1, 3] s :=
  (eq_optimalValue_of_bellman_eq hM₂ le_rfl (by norm_num) (bellman₂ _)).symm

-- The second state first, then the first.
private def σ₂ (k : ℕ) : Fin 2 := if k = 0 then 1 else 0

private theorem backups₂_one : backups M₂ 0 (fun _ ↦ 0) σ₂ 1 = ![0, 3] := by
  funext s
  fin_cases s <;> simp [backups, σ₂, bellman₂]

private theorem backups₂ (k : ℕ) : backups M₂ 0 (fun _ ↦ 0) σ₂ (k + 2) = fun s ↦ ![1, 3] s := by
  induction k with
  | zero =>
    funext s
    rw [backups, backups₂_one, bellman₂]
    fin_cases s <;> simp [σ₂]
  | succ k ih =>
    funext s
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, backups, ih, bellman₂]
    fin_cases s <;> simp [σ₂]

private theorem largest₂ : IsLargestResidual M₂ 0 (fun _ ↦ 0) σ₂ := by
  intro k s
  rw [bellman₂]
  rcases k with _ | _ | k
  · fin_cases s <;> norm_num [backups, σ₂]
  · rw [backups₂_one]
    fin_cases s <;> norm_num [σ₂]
  · rw [backups₂ k]
    simp

-- After one backup the total error `1` is at most `(1 - 1/2) · 4 = 2`.
example : ∑ s, (optimalValue M₂ 0 hM₂ le_rfl (by norm_num) s - backups M₂ 0 (fun _ ↦ 0) σ₂ 1 s) ≤
      (1 - (1 - 0) / Fintype.card (Fin 2)) ^ 1 *
        ∑ s, (optimalValue M₂ 0 hM₂ le_rfl (by norm_num) s - 0) ∧
    ∑ s, (optimalValue M₂ 0 hM₂ le_rfl (by norm_num) s - backups M₂ 0 (fun _ ↦ 0) σ₂ 1 s) = 1 ∧
    (1 - (1 - 0) / Fintype.card (Fin 2)) ^ 1 *
        ∑ s, (optimalValue M₂ 0 hM₂ le_rfl (by norm_num) s - 0) = (2 : ℝ) := by
  refine ⟨(sum_optimalValue_sub_backups_le hM₂ le_rfl (by norm_num) largest₂).1 1, ?_, ?_⟩
  · rw [optimal₂, backups₂_one]; norm_num [Fin.sum_univ_two]
  · rw [optimal₂]; norm_num [Fin.sum_univ_two]

-- After two backups the values are optimal.
example : backups M₂ 0 (fun _ ↦ 0) σ₂ 2 = optimalValue M₂ 0 hM₂ le_rfl (by norm_num) := by
  rw [optimal₂, backups₂ 0]

end Cslib.Algorithms.Lean.MarkovDecision.PrioritizedBackups
