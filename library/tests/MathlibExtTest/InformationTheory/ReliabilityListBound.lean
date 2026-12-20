/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReliabilityListBound
import Mathlib.Tactic

/-! # Rowwise hard decisions discard reliability magnitudes

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.2, Proposition 5.10, pp. 137–138; the source treats hard decisions. The positive normalized soft table below tests the finite refinement here.
-/

open InformationTheory.Reliability Finset
private def C (b : Bool) (j : Fin 3) := if j = 0 then b else !b
private noncomputable def R (j : Fin 3) (b : Bool) : ℝ :=
  if j = 0 then (if b then 1 / 10 else 9 / 10) else (if b then 2 / 5 else 3 / 5)
private lemma B : baseline R = 3 / 2 := by
  norm_num [baseline, R, Fin.sum_univ_three, Fintype.sum_bool]
private lemma E : energy R = 9 / 25 := by norm_num [energy, R, Fin.sum_univ_three, Fintype.sum_bool]
private lemma sc (b : Bool) : score R (C b) = if b then 13 / 10 else 17 / 10 := by
  cases b <;> norm_num [score, R, C, Fin.sum_univ_three]

-- Every row favors zero. Nevertheless 011 scores higher than 100: a radius about 000
-- that retains the former must also retain the latter. No choice of hard radius fixes this.
example : (∀ j, R j true < R j false) ∧ ∀ r : ℕ,
    hammingDist (C false) (fun _ ↦ false) ≤ r → hammingDist (C true) (fun _ ↦ false) ≤ r := by
  constructor
  · intro j; fin_cases j <;> norm_num [R]
  · intro _ h
    exact (by decide : hammingDist (C true) _ ≤ hammingDist (C false) (fun _ ↦ false)).trans h

-- The soft inclusive threshold is attained exactly by 011. Its Johnson quotient is
-- 54/29, so the theorem certifies at most one label, not just fewer than two on inspection.
example : (univ.filter fun b ↦ (17 / 10 : ℝ) ≤ score R (C b)) = {false} := by
  ext b; cases b <;> norm_num [sc]
example : (univ.filter fun b ↦ (17 / 10 : ℝ) ≤ score R (C b)).card ≤ 1 := by
  have sep : ∀ i ∈ univ, ∀ k ∈ univ, i ≠ k → 3 ≤ hammingDist (C i) (C k) := by decide
  have H := list_size C univ R 3 sep (τ := 17 / 10) (by rw [B]; norm_num)
  norm_num [Fintype.card_fin, Fintype.card_bool, B, E] at H
  exact H.trans (Nat.le_of_lt_succ ((Nat.floor_lt (by norm_num)).mpr (by norm_num)))

-- At zero centered energy the inclusive threshold and its strict counterpart differ.
example (T : Finset Bool) : (T.filter fun b ↦ baseline (fun (_ : Fin 3) (_ : Bool) ↦ (2 : ℝ)) ≤
    score (fun _ _ ↦ 2) (C b)) = T :=
  (zero_energy (fun _ _ ↦ 2) C T (by norm_num [energy, Fintype.sum_bool])).2.1

-- The soft weights really are distributions, with both symbols possible in every row.
example (j : Fin 3) : (∑ b, R j b) = 1 ∧ 0 < R j true ∧ 0 < R j false := by
  fin_cases j <;> norm_num [Fintype.sum_bool, R]

-- At the attained threshold the strict list is empty, unlike the inclusive singleton.
example : (univ.filter fun b ↦ (17 / 10 : ℝ) < score R (C b)) = ∅ := by
  ext b; cases b <;> norm_num [sc]

-- Positive energy alone is not enough: for a one-bit hard reliability and d = 0,
-- the denominator at score one is zero. Any number of repeated labels can reach it.
example (k : ℕ) : let T := fun (_ : Unit) (b : Bool) ↦ if b then (1 : ℝ) else 0
    (1 - baseline T) ^ 2 - energy T * (1 / 2) = 0 ∧
    (univ.filter fun _ : Fin k ↦ (1 : ℝ) ≤ score T (fun _ ↦ true)).card = k := by
  intro T; norm_num [baseline, energy, T, score, Fintype.sum_bool]
