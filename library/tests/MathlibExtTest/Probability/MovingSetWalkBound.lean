/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MovingSetWalkBound
import Mathlib.Tactic

/-! # A target tracking a noisy directed rotation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.2, Theorem 4.17 p. 93 and Claim 4.21 p. 97 treat fixed
sets. Here the permitted vertex moves on a three-cycle. The first three transitions are a
pure rotation, a full reset and a half-noisy rotation; the rectangular product is attained. -/

open Finset Matrix MathlibExt.Probability.MovingSetWalk MathlibExt.Combinatorics.SpectralExpander

private noncomputable def mix (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ (if i + 1 = j then a else 0) + (1 - a) / 3
private noncomputable def l (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 0 else 1 / 2
private def site : ℕ → Fin 3 | 0 => 0 | n + 1 => site n + 1
private def target (k : ℕ) : Finset (Fin 3) := {site k}

private lemma lo k : 0 ≤ l k := by unfold l; split_ifs <;> norm_num
private lemma hi k : l k ≤ 1 := by unfold l; split_ifs <;> norm_num
private lemma ds k : mix (l k) ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · unfold mix; split <;> linarith [lo k, hi k]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, mix] <;> ring
  · fin_cases j <;> norm_num [Fin.sum_univ_three, mix] <;> ring

private lemma contract (k : ℕ) : IsSpectralBound (mix (l k)) (l k) := by
  intro x hx
  have act i : (mix (l k) *ᵥ x) i = l k * x (i + 1) := by
    simp [mix, mulVec, dotProduct, add_mul, sum_add_distrib, ← mul_sum, hx, ite_mul]
  apply le_of_eq; simp only [dotProduct, Fin.sum_univ_three, act]; norm_num; ring

example : mix (l 0) 0 1 = 1 ∧ mix (l 0) 1 0 = 0 := by norm_num [mix, l]

example : (∑ w, pathMass (fun k ↦ mix (l k)) target 0 3 w) / 3 ≤ 2 / 27 := by
  have h := survival (fun k ↦ mix (l k)) target ds l lo hi contract 3
  norm_num [target, Finset.prod_range_succ, l] at h ⊢
  exact h

example : (∑ w, pathMass (fun k ↦ mix (l k)) target 0 3 w) / 3 = 2 / 27 := by
  have h := exact_flow (fun k ↦ mix (l k)) target (fun k ↦ l k + (1 - l k) / 3) (by
    intro k i h; simp only [target, mem_singleton] at h; simp [target, mix, h, site]) 3
  norm_num [target, Finset.prod_range_succ, l] at h; exact h

example : let B (k : ℕ) : Finset Bool := if k = 1 then ∅ else univ
    (∑ w, pathMass (fun _ _ _ ↦ (1 / 2 : ℝ)) B 0 2 w) / 2 = 0 := by
  intro B; simpa [B, Finset.prod_range_succ] using uniform_reset B 2

-- A nonempty intermediate set of a different size: uniform reset visits all three masks.
example : let B (k : ℕ) : Finset (Fin 3) := if k = 0 then {0} else if k = 1 then {1, 2} else univ
    (∑ w, pathMass (fun _ _ _ ↦ (1 / 3 : ℝ)) B 0 2 w) / 3 = 2 / 9 := by
  intro B; have h := uniform_reset B 2
  norm_num [B, Finset.prod_range_succ] at h; exact h
