/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import MathlibExt.GameTheory.CISNim

/-! Boundary cases and concrete normal-play outcomes for three-heap Nim with deletions. -/

open Filter MetaMathlibExt.CISNim MetaMathlibExt.SpragueGrundy
open scoped Topology

set_option maxHeartbeats 80000

private def zeroPosition : Position ∅ := ⟨(0, 0, 0), by simp⟩
private def onePosition : Position ∅ := ⟨(1, 0, 0), by simp⟩

private theorem triple_representation : triple 1 2 3 = Sym.cons 1 (Sym.cons 2 (Sym.cons 3 Sym.nil)) := rfl

private theorem triple_rotation : triple 1 2 3 = triple 2 3 1 :=
  (Sym.cons_swap 1 2 _).trans (triple_swap_last 2 1 3)

private theorem empty_game_start : ((game ∅).start : Position ∅).1 = (1, 0, 0) := by
  rw [game_start]
  rfl

private theorem rank_of_one : (game ∅).rank onePosition = 1 := by
  rw [game_rank]
  rfl

private theorem move_from_one_to_zero : zeroPosition ∈ (game ∅).moves onePosition := by decide

private theorem no_move_to_self : onePosition ∉ moves ∅ onePosition := by
  rw [mem_moves]
  simp [onePosition]

private theorem zeroPosition_isP : IsP (game ∅) zeroPosition := by
  refine (isP_iff_forall_reductions ∅ 0 0 0 zeroPosition.property).mpr ?_
  simp

private theorem onePosition_not_isP : ¬ IsP (game ∅) onePosition := by
  intro hp
  have h := (isP_iff_forall_reductions ∅ 1 0 0 onePosition.property).mp hp
  exact h.1 0 (by decide) zeroPosition.property zeroPosition_isP

private theorem one_in_last_heap_is_not_p : ¬ IsP (game ∅) ⟨(0, 0, 1), by simp⟩ := by
  have h₁ := isP_swap ∅ 1 0 0 onePosition.property
  have h₂ := isP_swap_last ∅ 0 1 0 (by simp)
  exact fun hp => onePosition_not_isP (h₁.mpr (h₂.mpr hp))

-- Deleting the only possible child changes the same heap triple from N to P.
private theorem deleting_only_child_makes_p :
    ∃ h : triple 1 0 0 ∉ ({triple 0 0 0} : Finset (Sym ℕ 3)),
      IsP (game {triple 0 0 0}) ⟨(1, 0, 0), h⟩ := by
  have h : triple 1 0 0 ∉ ({triple 0 0 0} : Finset (Sym ℕ 3)) := by decide
  refine ⟨h, (isP_iff_forall_reductions _ 1 0 0 h).mpr ?_⟩
  refine ⟨fun a ha hF => ?_, by simp, by simp⟩
  have ha0 : a = 0 := Nat.lt_one_iff.mp ha
  exact (hF (by simp [ha0])).elim

private theorem count_at_zero (F : Finset (Sym ℕ 3)) : losingCount F 0 = 0 := by
  rw [losingCount_eq_card]
  simp

private theorem count_at_one : losingCount ∅ 1 = 1 := by
  rw [losingCount_eq_card]
  simp only [Finset.range_one, Finset.product_eq_sprod, Finset.singleton_product_singleton,
    Finset.filter_singleton]
  rw [ite_eq_left ⟨le_rfl, le_rfl, zeroPosition.property, zeroPosition_isP⟩]
  rfl

private theorem count_at_one_forbidden : losingCount {triple 0 0 0} 1 = 0 := by
  rw [losingCount_eq_card]
  simp [Finset.range_one]

private theorem nonzero_limit_at_one : ∃ L : ℝ, L ≠ 0 ∧ Tendsto
    (fun k : ℕ => (losingCount {triple 0 0 0} (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2)
    atTop (𝓝 L) := by
  simpa using exists_tendsto_losingCount_div_sq_ne_zero {triple 0 0 0} 1 (by decide)

private theorem limit_bound_at_three : ∃ L : ℝ, (1 : ℝ) / 384 ≤ L ∧ Tendsto
    (fun k : ℕ => (losingCount ∅ (3 * 2 ^ k) : ℝ) / ((3 * 2 ^ k : ℕ) : ℝ) ^ 2)
    atTop (𝓝 L) :=
  exists_tendsto_losingCount_div_sq_ge ∅ 3 (by decide)

private theorem nonzero_limit_fails_at_zero : ¬ ∃ L : ℝ, L ≠ 0 ∧ Tendsto
    (fun k : ℕ => (losingCount ∅ (0 * 2 ^ k) : ℝ) / ((0 * 2 ^ k : ℕ) : ℝ) ^ 2)
    atTop (𝓝 L) := by
  rintro ⟨L, hne, hL⟩
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by simpa using hL
  exact hne (tendsto_nhds_unique hzero tendsto_const_nhds)
