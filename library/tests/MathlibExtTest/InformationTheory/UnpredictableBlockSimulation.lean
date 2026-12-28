/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnpredictableBlockSimulation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A dependent source and a nonconstant seed vote

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, p. 170 and §6.3.1, Theorem 6.29, p. 191; the kernel, exceptional table row and numerical amplification below are finite tests devised here, not the book's hash construction.
-/

open InformationTheory.UnpredictableBlock Finset

private noncomputable def kernel (h : List Bool) : ℝ :=
  if h.getLast? = some true then 3 / 4 else 1 / 4

private lemma sv : Unpredictable kernel (1 / 4) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩; unfold kernel; split_ifs <;> constructor <;> norm_num

-- Two consecutive true bits saturate the conditional cap after true, but not after false.
example : mass kernel [true] [true, true] = 9 / 16 ∧ mass kernel [false] [true, true] = 3 / 16 := by
  norm_num [mass, kernel]

private abbrev Block := Fin 10 → Bool
private def special : Block := fun _ ↦ true
private def table (w : Block) (i : Fin 8) := if w = special then 0 else i
private def algorithm (r : Fin 8) := decide (r = 0)

-- Only the all-true row disturbs uniformity, by at most that row’s mass.
private lemma extracts : Extracts table ((1 - 1 / 4) ^ 10) (1 / 16) := by
  intro a ha hs T
  let d := (T.card : ℝ) / 8
  have he w : (univ.filter fun i ↦ table w i ∈ T).card / (8 : ℝ) ≤
      d + (if w = special then 1 else 0) := by
    by_cases H : w = special
    · rw [ite_eq_left H]; have hn := card_le_univ (univ.filter fun i ↦ table w i ∈ T)
      have hh : ((univ.filter fun i ↦ table w i ∈ T).card : ℝ) ≤ 8 := by exact_mod_cast hn
      dsimp [d]; have := Nat.cast_nonneg (α := ℝ) T.card; linarith
    · simp [table, H, d]
  have H := sum_le_sum (s := univ) (fun w _ ↦ mul_le_mul_of_nonneg_left (he w) (ha w).1)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul] at H
  simp [mul_ite] at H
  have ha' := (ha special).2; norm_num at ha'; change _ ≤ d + 1 / 16; linarith

example : vote (fun i ↦ algorithm (table special i)) = true ∧
    vote (fun i ↦ algorithm (table (fun _ ↦ false) i)) = false := by decide

-- Repeated, nonconstant eight-seed votes on one raw string give exponential decay.
example (r : ℕ) (h : List Bool) :
    let B (W : Fin (2 * r) → Block) := vote (fun j ↦ vote (fun i ↦ algorithm (table (W j) i)))
    (∑ s, if B (blocks (2 * r) 10 s) ≠ false then mass kernel h (List.ofFn s) else 0) ≤
      (15 / 16 : ℝ) ^ r := by
  intro B; rw [raw_error]
  have ha : ((univ.filter fun y ↦ algorithm y ≠ false).card : ℝ) / 8 ≤ 1 / 8 := by
    rw [show (univ.filter fun y ↦ algorithm y ≠ false).card = 1 by decide]; norm_num
  have H := (amplified sv table extracts algorithm false ha h r (3 / 8) (by norm_num)
    (by constructor <;> norm_num)).1
  convert H using 1; norm_num
