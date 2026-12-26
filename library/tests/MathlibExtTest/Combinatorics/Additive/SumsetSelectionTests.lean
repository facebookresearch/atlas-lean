/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.Combinatorics.Additive.SumsetSelection

/-! # Tests for finite-field sumset selection -/

open scoped BigOperators Pointwise

open Classical in
-- Dimension zero contains one vector. A cover of its singleton sumset needs a selection.
private theorem dimension_zero_cover (K : Type*) [Field K] [Finite K] :
    ∃ S T : Finset (Fin 0 → K), S ⊆ {0} ∧ T ⊆ {0} ∧
      ¬ (S.card + T.card = 0) ∧
      (S + {0}) ∪ ({0} + T) = ({0} : Finset (Fin 0 → K)) := by
  obtain ⟨S, T, hS, hT, _, hcover⟩ :=
    Finset.exists_small_sumset_cover K 0 {0} {0}
  have hsingleton : ({0} : Finset (Fin 0 → K)) + {0} = {0} := by simp
  rw [hsingleton] at hcover
  refine ⟨S, T, hS, hT, ?_, hcover⟩
  intro hzero
  have hSzero : S.card = 0 := by omega
  have hTzero : T.card = 0 := by omega
  simp [Finset.card_eq_zero.mp hSzero, Finset.card_eq_zero.mp hTzero] at hcover
  exact Finset.notMem_empty (0 : Fin 0 → K)
    (hcover.symm ▸ Finset.mem_singleton_self (0 : Fin 0 → K))

open Classical in
private theorem empty_left_cover (K : Type*) [Field K] [Finite K] {n : ℕ} (T : Finset (Fin n → K)) :
    ∃ T' : Finset (Fin n → K), T' ⊆ T ∧
      ((∅ : Finset (Fin n → K)) + T) ∪ ((∅ : Finset (Fin n → K)) + T') = ∅ := by
  obtain ⟨S', T', hS', hT', _, hcover⟩ := Finset.exists_small_sumset_cover K n ∅ T
  rw [Finset.subset_empty.mp hS', Finset.empty_add] at hcover
  exact ⟨T', hT', hcover⟩

open Classical in
private theorem empty_right_cover (K : Type*) [Field K] [Finite K] {n : ℕ} (S : Finset (Fin n → K)) :
    ∃ S' : Finset (Fin n → K), S' ⊆ S ∧
      (S' + (∅ : Finset (Fin n → K))) ∪ (S + (∅ : Finset (Fin n → K))) = ∅ := by
  obtain ⟨S', T', hS', hT', _, hcover⟩ := Finset.exists_small_sumset_cover K n S ∅
  rw [Finset.subset_empty.mp hT'] at hcover
  exact ⟨S', hS', hcover.trans (Finset.add_empty _)⟩

-- The four admissible tuples have degree zero or one, with degree one at the cutoff.
-- The resulting bound of 12 rules out selecting both full eight-element finsets.
private theorem zmod_two_cover :
    ∃ S T : Finset (Fin 3 → ZMod 2), S.card + T.card ≤ 12 ∧
      (S + Finset.univ) ∪ (Finset.univ + T) = Finset.univ + Finset.univ := by
  obtain ⟨S, T, _, _, hcard, hcover⟩ :=
    Finset.exists_small_sumset_cover (ZMod 2) 3 Finset.univ Finset.univ
  rw [Nat.card_eq_fintype_card, ZMod.card] at hcard
  have hcount : (Finset.univ.filter fun a : Fin 3 → Fin 2 =>
      3 * (∑ i, (a i).val) ≤ (2 - 1) * 3).card = 4 := by decide
  rw [hcount] at hcard
  exact ⟨S, T, hcard, hcover⟩

open Classical in
-- An infinite field gives an empty exponent space in dimension one, but a singleton sumset.
private theorem infinite_field_hypothesis (K : Type*) [Field K] [Infinite K] :
    ¬ ∃ S T : Finset (Fin 1 → K),
      S.card + T.card ≤ 3 * (Finset.univ.filter fun a : Fin 1 → Fin (Nat.card K) =>
        3 * (∑ i, (a i).val) ≤ (Nat.card K - 1) * 1).card ∧
      (S + {0}) ∪ ({0} + T) = ({0} : Finset (Fin 1 → K)) := by
  fail_if_success
    have := Finset.exists_small_sumset_cover K 1 {0} {0}
  rintro ⟨S, T, hcard, hcover⟩
  rw [Nat.card_eq_zero_of_infinite] at hcard
  have hempty : (Finset.univ : Finset (Fin 1 → Fin 0)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a _
    exact Fin.elim0 (a 0)
  simp only [hempty, Finset.filter_empty, Finset.card_empty, Nat.mul_zero] at hcard
  have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [hS, hT] at hcover
  exact Finset.notMem_empty (0 : Fin 1 → K)
    (hcover.symm ▸ Finset.mem_singleton_self (0 : Fin 1 → K))
