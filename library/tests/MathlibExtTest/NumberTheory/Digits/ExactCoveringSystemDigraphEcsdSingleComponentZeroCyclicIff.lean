/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentZeroCyclicIff
import Mathlib.Tactic.NormNum

/-!
# Tests for degree-2 ECSDs with one component and zero on a cycle

These examples cover both orders and both signs of the mixed-slope rules,
negative-slope systems with differences three and nine, the maximum-offset
boundary, failure of each negative-slope arithmetic condition, positive slopes,
and the excluded consecutive-offset case.

Statements from Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107.
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace ExactCoveringSystemDigraphEcsdSingleComponentZeroCyclicIff

open MetaMathlibExt Relation

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![2, -2] ![0, 1]) m n) ∧
    TransGen (ecsdAdj ![2, -2] ![0, 1]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (2) (-2) (0) (1)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![2, -2] ![0, -1]) m n) ∧
    TransGen (ecsdAdj ![2, -2] ![0, -1]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (2) (-2) (0) (-1)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, 2] ![1, 0]) m n) ∧
    TransGen (ecsdAdj ![-2, 2] ![1, 0]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (-2) (2) (1) (0)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, 2] ![-1, 0]) m n) ∧
    TransGen (ecsdAdj ![-2, 2] ![-1, 0]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (-2) (2) (-1) (0)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![1, 4]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![1, 4]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (-2) (-2) (1) (4)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num
  exact ⟨1, by norm_num⟩

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![-1, -4]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![-1, -4]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (-2) (-2) (-1) (-4)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num
  exact ⟨1, by norm_num⟩

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![1, 10]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![1, 10]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (-2) (-2) (1) (10)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num
  exact ⟨2, by norm_num⟩

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![8, 17]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![8, 17]) 0 0 := by
  apply (ecsd_single_component_zero_cyclic_iff (-2) (-2) (8) (17)
    (by decide) (by decide) (by decide) (by decide)).mpr
  norm_num
  exact ⟨2, by norm_num⟩

example : ¬ ((∀ m n : ℤ, EqvGen (ecsdAdj ![2, 2] ![0, 1]) m n) ∧
    TransGen (ecsdAdj ![2, 2] ![0, 1]) 0 0) := by
  intro h
  have hh := (ecsd_single_component_zero_cyclic_iff (2) (2) (0) (1)
    (by decide) (by decide) (by decide) (by decide)).mp h
  norm_num at hh

example : ¬ ((∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![0, 3]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![0, 3]) 0 0) := by
  intro h
  have hh := (ecsd_single_component_zero_cyclic_iff (-2) (-2) (0) (3)
    (by decide) (by decide) (by decide) (by decide)).mp h
  norm_num at hh

example : ¬ ((∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![10, 19]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![10, 19]) 0 0) := by
  intro h
  have hh := (ecsd_single_component_zero_cyclic_iff (-2) (-2) (10) (19)
    (by decide) (by decide) (by decide) (by decide)).mp h
  norm_num at hh

example : ¬ ((∀ m n : ℤ, EqvGen (ecsdAdj ![2, -2] ![1, 2]) m n) ∧
    TransGen (ecsdAdj ![2, -2] ![1, 2]) 0 0) := by
  intro h
  have hh := (ecsd_single_component_zero_cyclic_iff (2) (-2) (1) (2)
    (by decide) (by decide) (by decide) (by decide)).mp h
  norm_num at hh

example : ¬ ((∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![2, 7]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![2, 7]) 0 0) := by
  intro h
  have hh := (ecsd_single_component_zero_cyclic_iff (-2) (-2) 2 7
    (by decide) (by decide) (by decide) (by decide)).mp h
  norm_num at hh
  obtain ⟨m, hm⟩ := hh
  cases m with
  | zero => norm_num at hm
  | succ k =>
    have hd : (3 : ℤ) ∣ 5 := by
      rw [hm, pow_succ]
      exact dvd_mul_left _ _
    norm_num at hd

example : (∀ m n : ℤ, EqvGen (ecsdAdj ![-2, -2] ![1, 2]) m n) ∧
    TransGen (ecsdAdj ![-2, -2] ![1, 2]) 0 0 ∧
      ¬ max |(1 : ℤ)| |(2 : ℤ)| ≤ 2 * |(1 : ℤ) - 2| - 1 := by
  have reach (n : ℤ) : EqvGen (ecsdAdj ![-2, -2] ![1, 2]) 0 n := by
    induction hn : (3 * n - 1).natAbs using Nat.strong_induction_on generalizing n with
    | ind k ih =>
      by_cases h0 : n = 0
      · subst n
        exact .refl _
      have parent : ∃ p : ℤ, ecsdAdj ![-2, -2] ![1, 2] p n := by
        by_cases he : n % 2 = 1
        · exact ⟨(1 - n) / 2, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega))⟩
        · exact ⟨(2 - n) / 2, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))⟩
      obtain ⟨p, he⟩ := parent
      have hlt : (3 * p - 1).natAbs < k := by
        have hna := Int.natCast_natAbs (3 * n - 1)
        have hpa := Int.natCast_natAbs (3 * p - 1)
        rw [← hn]
        rw [ecsdAdj_two] at he
        rcases he with he | he <;> omega
      exact .trans _ _ _ (ih _ hlt p rfl) (.rel _ _ he)
  refine ⟨fun m n => .trans _ _ _ (.symm _ _ (reach m)) (reach n), ?_, by norm_num⟩
  have h01 : ecsdAdj ![-2, -2] ![1, 2] 0 1 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
  have h10 : ecsdAdj ![-2, -2] ![1, 2] 1 0 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  exact (TransGen.single h01).tail h10

end ExactCoveringSystemDigraphEcsdSingleComponentZeroCyclicIff
end MathlibExtTest.NumberTheory.Digits
