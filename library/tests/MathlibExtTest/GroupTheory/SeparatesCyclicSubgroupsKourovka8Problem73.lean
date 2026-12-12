/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SeparatesCyclicSubgroupsKourovka8Problem73
import Mathlib.Tactic.FinCases

open MathlibExt.GroupTheory.SeparatesCyclicSubgroupsKourovka8Problem73Wanted
open Podufalov Multiplicative SemidirectProduct Subgroup

private abbrev q : Complement := ofAdd (1, 1)
private abbrev a : Counterexample := inl diagonal

-- The complement element `(1, 1)` acts on the four planes by `T`, `T`, `T²`, and the identity.
private theorem test_weights :
    weight q 0 = 1 ∧ weight q 1 = 1 ∧ weight q 2 = 2 ∧ weight q 3 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := weight_values q
  exact ⟨h0, h1, h2.trans (by decide), h3.trans (by decide)⟩

example :
    ((action q diagonal 0).toAdd = (0, 1)) ∧ ((action q diagonal 1).toAdd = (0, 1)) ∧
    ((action q diagonal 2).toAdd = (-1, -1)) ∧ ((action q diagonal 3).toAdd = (1, 0)) := by
  obtain ⟨h0, h1, h2, h3⟩ := test_weights
  simp only [action_apply, h0, h1, h2, h3]
  have h : (2 : ZMod 3).val = 2 := by decide
  simp [h, ZMod.val_one, pow_succ, MulAut.mul_apply, diagonal_apply, rotation_apply]

-- Conjugation introduces a nonzero second coordinate in the first plane, while all powers of
-- the original generator have zero second coordinate. The distinguished cyclic subgroup is not
-- normal, independently of the general cyclic-normal-subgroup theorem.
example : ¬ (zpowers a).Normal := by
  intro hn
  have hg := Normal.conj_mem a (mem_zpowers a) (inr q : Counterexample)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hg
  have h := congrArg (fun g : Counterexample => (g.left 0).toAdd.2) hk
  simp only [a, ← map_zpow, conj_inl, left_inl, right_inr, Pi.pow_apply, toAdd_zpow,
    Prod.smul_snd, diagonal_apply, action_apply, test_weights.1, ZMod.val_one, pow_one,
    rotation_apply, toAdd_ofAdd, sub_zero, smul_zero] at h
  have hnz : (1 : ZMod (blockPrime 0)) ≠ 0 := by
    rw [ne_eq, ← Nat.cast_one, ZMod.natCast_eq_zero_iff, blockPrime_values.1]
    decide
  exact hnz h.symm

-- The same conjugation fixes the 110th power: 110 is divisible by 2, 5 and 11, but not 17.
-- The common power is calculated without the theorem about all conjugate intersections.
example : zpowers a ⊓ zpowers ((inr q : Counterexample) * a * (inr q)⁻¹) ≠ ⊥ := by
  have hfix : action q (diagonal ^ 110) = diagonal ^ 110 := by
    funext i
    have hz (j : Fin 4) (hj : blockPrime j ∣ 110) : (diagonal ^ 110) j = 1 := by
      apply toAdd.injective
      rw [pow_diagonal_toAdd, toAdd_one]
      exact Prod.ext ((ZMod.natCast_eq_zero_iff 110 _).mpr hj) rfl
    obtain ⟨h0, h1, h2, _⟩ := blockPrime_values
    rw [action_apply]
    fin_cases i
    · rw [hz _ (h0 ▸ (by decide : 2 ∣ 110)), map_one]
    · rw [hz _ (h1 ▸ (by decide : 5 ∣ 110)), map_one]
    · rw [hz _ (h2 ▸ (by decide : 11 ∣ 110)), map_one]
    · change (rotation (blockPrime 3) ^ (weight q 3).val) ((diagonal ^ 110) 3) =
        (diagonal ^ 110) 3
      rw [test_weights.2.2.2]
      simp
  have he : ((inr q : Counterexample) * a * (inr q)⁻¹) ^ 110 = a ^ 110 := by
    simp only [a, conj_inl, right_inr, ← map_pow, hfix]
  intro h
  have hmem : a ^ 110 ∈ zpowers a ⊓ zpowers ((inr q : Counterexample) * a * (inr q)⁻¹) :=
    ⟨npow_mem_zpowers _ _, he ▸ npow_mem_zpowers _ _⟩
  rw [h, mem_bot] at hmem
  have hz : ((110 : ℕ) : ZMod (blockPrime 3)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, blockPrime_values.2.2.2]
    decide
  apply hz
  have hcoord := congrArg (fun g : Counterexample => (g.left 3).toAdd.1) hmem
  simpa only [a, ← map_pow, left_inl, one_left, Pi.one_apply, toAdd_one, pow_diagonal_toAdd,
    Prod.fst_zero] using hcoord

example : ¬ separatesCyclicIffNoCyclicNormal := separatesCyclicIffNoCyclicNormal_refuted
