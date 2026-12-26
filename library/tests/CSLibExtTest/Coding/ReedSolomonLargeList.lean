/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedSolomonLargeList
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace CSLibExtTest.Coding.ReedSolomonLargeList

open Cslib.CodingTheory.ReedSolomon Polynomial Finset

-- The family {0,X,X³,X³-X} has four distinct polynomials but just two evaluation words.
-- In particular its nonzero member X³-X is the zero function. Each member vanishes at 0,
-- and only the cubic coefficient lies above the degree cutoff of the ternary [3,2] code.
private noncomputable abbrev nullCubic : (ZMod 3)[X] := X ^ 3 - X

example : nullCubic ≠ 0 ∧ ∀ x : ZMod 3, nullCubic.eval x = 0 := by
  constructor
  · intro h
    have := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) h
    norm_num [nullCubic, coeff_X_pow, coeff_X] at this
  · intro x
    simp only [nullCubic, eval_sub, eval_pow, eval_X]
    fin_cases x <;> decide

example (α : Fin 3 ≃ ZMod 3) :
    ∃ y : Fin 3 → ZMod 3, 2 ≤ Nat.card
      {c : Fin 3 → ZMod 3 // c ∈ code α 2 ∧ hammingDist c y ≤ 2} := by
  classical
  let P : Finset (ZMod 3)[X] := {0, X, X ^ 3, nullCubic}
  have hsupp (p : (ZMod 3)[X]) (hp : p ∈ P) : p.support ⊆ range 2 ∪ {3} := by
    intro j hj
    by_contra h
    simp only [mem_union, mem_range, mem_singleton, not_or] at h
    have hj₁ : 1 ≠ j := by omega
    have hcoeff := mem_support_iff.mp hj
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [nullCubic, coeff_X_pow, coeff_X, h.2, Ne.symm h.2, hj₁, Ne.symm hj₁] at hcoeff
  have hz (p : (ZMod 3)[X]) (hp : p ∈ P) : 1 ≤ #{x : ZMod 3 | p.eval x = 0} := by
    refine card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [nullCubic]
  have hP : P.card = 4 := by
    have h₃ : ∀ u ∈ ({0, X} : Finset (ZMod 3)[X]),
        ∀ v ∈ ({X ^ 3, nullCubic} : Finset (ZMod 3)[X]), u ≠ v := by
      intro u hu v hv he
      have hh := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) he
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        norm_num [nullCubic, coeff_X_pow, coeff_X] at hh
    have hdiff : (X ^ 3 : (ZMod 3)[X]) ≠ nullCubic := by
      intro he
      have hh := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) he
      norm_num [nullCubic, coeff_X_pow, coeff_X] at hh
    simp [P, card_insert_of_notMem, hdiff, h₃ 0 (by simp) _ (by simp : X ^ 3 ∈ _),
      h₃ 0 (by simp) _ (by simp : nullCubic ∈ _), h₃ X (by simp) _ (by simp : X ^ 3 ∈ _),
      h₃ X (by simp) _ (by simp : nullCubic ∈ _), Ne.symm X_ne_zero]
  obtain ⟨y, h⟩ := exists_large_list_of_sparse_high_coeffs (b := 1) α (by decide : 2 ≤ 3) P {3}
    (by simp) hsupp hz
  refine ⟨y, ?_⟩
  rw [hP] at h
  change 4 ≤ 3 * Nat.card {c : Fin 3 → ZMod 3 // c ∈ code α 2 ∧ hammingDist c y ≤ 2} at h
  omega

end CSLibExtTest.Coding.ReedSolomonLargeList
