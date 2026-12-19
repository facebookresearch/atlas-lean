/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Avoid3214123
import Mathlib.Data.Fintype.Perm

/-! # Regression checks for the height-three Dyck path correspondence -/

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
open DyckStep (U D)

private abbrev avoids {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  (¬ ∃ a b c, a < b ∧ b < c ∧ σ c < σ b ∧ σ b < σ a) ∧
  (¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ σ b < σ c ∧ σ c < σ d ∧ σ d < σ a)

private abbrev staysInStrip (p : DyckWord) : Prop :=
  ∀ i : Fin (p.toList.length + 1),
    let b : ℤ := ((p.toList.take i).count U : ℤ) - (p.toList.take i).count D
    0 ≤ b ∧ b ≤ 3

-- These are independent finite scans, not the two-step recurrence or the permutation count.
private theorem card_perms_via_scan (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} =
      Fintype.card {σ : Equiv.Perm (Fin n) // avoids σ} := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := avoids) fun σ ↦ by
    rw [hasPattern_pat321_iff, hasPattern_pat4123_iff]), Nat.card_eq_fintype_card]

private theorem card_paths_via_scan (n : ℕ) :
    Nat.card {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p} =
      Fintype.card {p : {p : DyckWord // p.semilength = n} // staysInStrip p.val} := by
  rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (Equiv.subtypeEquivRight fun p ↦ MetaMathlibExt.isDyckHeightAtMostThree_iff_prefix_balance p.val)),
    Nat.card_eq_fintype_card]

-- At zero, both sets are singletons. At four, the Dyck path UUUUDDDD is the only
-- semilength-four Dyck word removed by the bound; both sides have 13 elements.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example :
    Nat.card {σ : Equiv.Perm (Fin 0) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} = 1 ∧
    Nat.card {p : DyckWord // p.semilength = 0 ∧ IsDyckHeightAtMostThree p} = 1 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} = 13 ∧
    Nat.card {p : DyckWord // p.semilength = 4 ∧ IsDyckHeightAtMostThree p} = 13 := by
  simp only [card_perms_via_scan, card_paths_via_scan]
  decide +kernel

example : Nonempty ({σ : Equiv.Perm (Fin 4) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} ≃
    {p : DyckWord // p.semilength = 4 ∧ IsDyckHeightAtMostThree p}) :=
  avoid_321_4123_equiv_dyck_height_le_three 4
