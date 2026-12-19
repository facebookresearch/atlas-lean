/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.VariationInformationEquality
import Mathlib.Algebra.BigOperators.Fin

open InformationTheory.VariationInformation Finset

-- A constant-output channel preserves TV-information only if a normalised table factors.
-- Normalisation matters: the all-ones `2×2` table gives `6` before and after, yet does not factor.
example (P : Bool → Bool → ℝ) (hP : ∑ x, ∑ y, P x y = 1)
    (h : (∑ x, ∑ _z : Unit, |(∑ y, P x y * 1) - (∑ _j : Unit, ∑ y, P x y * 1) *
        ∑ i, ∑ y, P i y * 1|) / 2 = (∑ x, ∑ y, |P x y - (∑ j, P x j) * ∑ i, P i y|) / 2) :
    ∀ x y, P x y = (∑ j, P x j) * ∑ i, P i y := by
  have hc := variation_information_preserved_iff P (fun _ (_ : Unit) => (1 : ℝ))
    (by intros; norm_num) (by simp)
  have hs := hc.mp h
  intro x y
  have hcol : ∑ y, ∑ i, P i y = 1 := by rw [Finset.sum_comm, hP]
  have hsum : ∑ y, (P x y - (∑ j, P x j) * ∑ i, P i y) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_one, sub_self]
  rcases hs x () with hpos | hneg
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hpos y one_pos)).mp hsum y
      (Finset.mem_univ y)
    linarith
  · have := (Finset.sum_eq_zero_iff_of_nonpos (fun y _ => hneg y one_pos)).mp hsum y
      (Finset.mem_univ y)
    linarith

-- The normalised diagonal law loses all its TV-information `1/2` under a constant channel.
example : let P := fun x y : Bool => if x = y then (1 / 2 : ℝ) else 0
    let Q := fun x (_ : Unit) => ∑ y, P x y * 1
    (∑ x, ∑ z, |Q x z - (∑ j, Q x j) * ∑ i, Q i z|) / 2 = 0 ∧
      (∑ x, ∑ y, |P x y - (∑ j, P x j) * ∑ i, P i y|) / 2 = 1 / 2 := by
  intro P Q
  norm_num [P, Q, Fintype.sum_bool]

-- A channel that splits one input between two outputs keeps TV-information `3/10`: at each
-- output only one input contributes, so no signs cancel.
example : let P := fun x y : Bool => if x = y then (2 / 5 : ℝ) else 1 / 10
    let K := fun (y : Bool) (z : Fin 3) => if y then (if z = 2 then (1 : ℝ) else 0)
      else (if z = 2 then 0 else 1 / 2)
    let Q := fun x z => ∑ y, P x y * K y z
    (∀ y z, 0 ≤ K y z) ∧ (∀ y, ∑ z, K y z = 1) ∧ K false 0 = 1 / 2 ∧
      (∑ x, ∑ z, |Q x z - (∑ j, Q x j) * ∑ i, Q i z|) / 2 = 3 / 10 ∧
      (∑ x, ∑ y, |P x y - (∑ j, P x j) * ∑ i, P i y|) / 2 = 3 / 10 := by
  intro P K Q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y z; cases y <;> fin_cases z <;> norm_num [K]
  · intro y; cases y <;> norm_num [K, Fin.sum_univ_three]
  · norm_num [K]
  · norm_num [Q, P, K, Fintype.sum_bool, Fin.sum_univ_three]
  · norm_num [P, Fintype.sum_bool]
