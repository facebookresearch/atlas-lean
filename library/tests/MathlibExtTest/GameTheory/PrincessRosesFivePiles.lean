/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesFivePiles
import MathlibExt.GameTheory.SpragueGrundyZero
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt

open SpragueGrundy

-- An independent count of the moves in the small game with at most three roses,
-- each on its own pile. Every successor of a three-rose position has one or two
-- roses; from either of those totals, taking all remaining roses is legal.
private theorem binary_zero_iff (p : Fin 5 → ℕ) (hp : ∀ i, p i ≤ 1) (hlim : ∑ i, p i ≤ 3) :
    Equiv (princessRoses p) (nimHeap 0) ↔ (∑ i, p i) = 0 ∨ (∑ i, p i) = 3 := by
  have emptyGame : Equiv (princessRoses (fun _ : Fin 5 => 0)) (nimHeap 0) := by
    refine (princessRoses_equiv_nimHeap_iff_mex_options _ _).mpr ⟨?_, fun m hm => ?_⟩
    · intro q hq
      exact (Nat.not_lt_zero _ (by simpa only [Finset.sum_const_zero] using hq.2.1)).elim
    · exact (Nat.not_lt_zero m hm).elim
  rw [princessRoses_equiv_nimHeap_iff_mex_options]
  simp only [Nat.not_lt_zero, false_implies, implies_true, and_true]
  constructor
  · intro h
    by_contra hbad
    apply h (fun _ => 0) _ emptyGame
    simp only [Finset.sum_const_zero, Nat.zero_add, Nat.zero_le, true_and]
    exact ⟨hp, by omega, by omega⟩
  · rintro (h | h) q ⟨hb, hlo, hhi⟩ hq
    · omega
    · rw [princessRoses_equiv_nimHeap_iff_mex_options] at hq
      apply hq.1 (fun _ => 0) _ emptyGame
      simp only [Finset.sum_const_zero, Nat.zero_add, Nat.zero_le, true_and]
      exact ⟨fun i => (hb i).1.trans (hp i), by omega, by omega⟩

-- Check both sides without using the five-pile theorem: all-zero and three distinct
-- single roses are P-positions; two distinct single roses are not.
example : IsP (princessRoses ![0, 0, 0, 0, 0]) (princessRoses ![0, 0, 0, 0, 0]).start :=
  (isP_start_iff_of_equiv_nimHeap _ 0
    ((binary_zero_iff _ (by decide) (by decide)).mpr (by decide))).mpr rfl

example : IsP (princessRoses ![1, 1, 1, 0, 0]) (princessRoses ![1, 1, 1, 0, 0]).start :=
  (isP_start_iff_of_equiv_nimHeap _ 0
    ((binary_zero_iff _ (by decide) (by decide)).mpr (by decide))).mpr rfl

example : ¬ Equiv (princessRoses ![1, 1, 0, 0, 0]) (nimHeap 0) :=
  fun h => (by decide : ¬ ((∑ i, (![1, 1, 0, 0, 0] : Fin 5 → ℕ) i) = 0 ∨
    (∑ i, (![1, 1, 0, 0, 0] : Fin 5 → ℕ) i) = 3))
      ((binary_zero_iff _ (by decide) (by decide)).mp h)

example : (Even (0 : ℕ) ∧ Even (0 : ℕ) ∧ Even (0 : ℕ) ∧ Even (0 : ℕ) ∧ Even (0 : ℕ)) ∧
    (Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Even (0 : ℕ) ∧ Even (0 : ℕ)) := by decide

-- Client check at a five-nonempty-pile position with the fourth parity pattern.
example : IsP (princessRoses ![3, 2, 2, 1, 1]) (princessRoses ![3, 2, 2, 1, 1]).start :=
  (princessRoses_five_piles_isP_iff 3 2 2 1 1 (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

end MetaMathlibExt
