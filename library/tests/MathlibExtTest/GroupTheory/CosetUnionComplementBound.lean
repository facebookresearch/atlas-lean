/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CosetUnionComplementBound
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the coset complement bound

A point stabilizer in `S₃` has distinct left and right translates by the same transposition.
In the cyclic group of order four, two cosets can leave just one point, attaining the bound.
-/

open MathlibExt.GroupTheory.CosetUnionComplementBoundWanted

private def mixed {G : Type} [Group G] (H K : Subgroup G) (a b : G) (i : Fin 2) : Set G :=
  if i = 0 then {x | a⁻¹ * x ∈ H} else {x | x * b⁻¹ ∈ K}

private lemma mixed_cosets {G : Type} [Group G] (H K : Subgroup G) (a b : G) (i : Fin 2) :
    IsLeftOrRightCoset (mixed H K a b i) := by
  by_cases hi : i = 0
  · exact ⟨H, a, Or.inl (by simp [mixed, hi])⟩
  · exact ⟨K, b, Or.inr (by simp [mixed, hi])⟩

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev swap01 : S3 := Equiv.swap 0 1
private abbrev stab := MulAction.stabilizer S3 (0 : Fin 3)
private abbrev permCosets := mixed stab stab swap01 swap01

-- The three-cycle belongs to the left translate, but not to the right translate.
example : let p : S3 := swap01 * Equiv.swap 1 2; p ∈ permCosets 0 ∧ p ∉ permCosets 1 := by
  change (swap01⁻¹ * (swap01 * Equiv.swap 1 2) : S3) 0 = 0 ∧
    ¬ ((swap01 * Equiv.swap 1 2) * swap01⁻¹ : S3) 0 = 0
  decide

example : Nat.card S3 ≤ 2 ^ 2 * Nat.card {p : S3 // ∀ i, p ∉ permCosets i} := by
  apply conjecture_holds S3 2 permCosets (mixed_cosets stab stab swap01 swap01)
  refine ⟨1, ?_⟩
  intro i
  fin_cases i
  · change ¬ (swap01⁻¹ * 1 : S3) 0 = 0
    decide
  · change ¬ (1 * swap01⁻¹ : S3) 0 = 0
    decide

private abbrev C4 := Multiplicative (ZMod 4)

private def evens : Subgroup C4 where
  carrier := {x | x.toAdd = 0 ∨ x.toAdd = 2}
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    change x.toAdd + y.toAdd = 0 ∨ x.toAdd + y.toAdd = 2
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
  inv_mem' := by
    intro x hx
    change -x.toAdd = 0 ∨ -x.toAdd = 2
    rcases hx with hx | hx <;> rw [hx] <;> decide

private abbrev cyclicCosets := mixed evens ⊥ 1 (Multiplicative.ofAdd 1)

private lemma only_three (x : C4) : (∀ i, x ∉ cyclicCosets i) ↔ x = Multiplicative.ofAdd 3 := by
  change (∀ i : Fin 2, x ∉ mixed evens ⊥ 1 (Multiplicative.ofAdd 1) i) ↔ _
  simp only [Fin.forall_fin_two, mixed, ite_eq_left, one_ne_zero, Set.mem_ofPred_eq,
    inv_one, one_mul, Subgroup.mem_bot, mul_inv_eq_one]
  revert x
  change ∀ x : Fin 4, (¬(x = 0 ∨ x = 2) ∧ x ≠ 1) ↔ x = 3
  decide

example : Nat.card C4 ≤ 2 ^ 2 * Nat.card {x : C4 // ∀ i, x ∉ cyclicCosets i} := by
  apply conjecture_holds C4 2 cyclicCosets (mixed_cosets evens ⊥ 1 (Multiplicative.ofAdd 1))
  exact ⟨Multiplicative.ofAdd 3, (only_three _).2 rfl⟩
