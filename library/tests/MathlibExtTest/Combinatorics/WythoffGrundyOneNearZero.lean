/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffGrundyOneNearZero
import Mathlib.Tactic

/-!
# Tests of the proximity bound

The first two ordered Grundy-one positions are `(0, 1)` and `(2, 2)`. The three-by-three
corner below checks their hypotheses directly from the ordinary moves, including the diagonal.
-/

namespace MetaMathlibExt

private def corner (x y : ℕ) : ℕ := #[0, 1, 2, 1, 2, 0, 2, 0, 1][3 * x + y]!

private def absent (f : ℕ → ℕ → ℕ) (x y k : ℕ) : Prop :=
  (∀ i : Fin x, f i y ≠ k) ∧ (∀ j : Fin y, f x j ≠ k) ∧
    (∀ t : Fin (min x y), f (x - (t.val + 1)) (y - (t.val + 1)) ≠ k)

private instance (f : ℕ → ℕ → ℕ) (x y k : ℕ) : Decidable (absent f x y k) := by
  unfold absent; infer_instance

private theorem corner_check : ∀ x y : Fin 3, absent corner x y (corner x y) ∧
    ∀ k : Fin (corner x y), ¬ absent corner x y k := by decide

private theorem corner_value (x y : ℕ) (hx : x < 3) (hy : y < 3) :
    wythoffPassGrundy x y false = corner x y := by
  have ih (u v : ℕ) (a : u ≤ x) (b : v ≤ y) (c : u + v < x + y) :=
    corner_value u v (by omega) (by omega)
  let S := {m : ℕ | absent corner x y m}
  have eqn : wythoffPassGrundy x y false = sInf S := by
    rw [wythoffPassGrundy, wythoffExtraMoveGrundy_eq]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    change _ ↔ absent corner x y k
    constructor
    · rintro ⟨a, b, d, _⟩
      refine ⟨fun i => ?_, fun j => ?_, fun t => ?_⟩
      · rw [← ih i y (by omega) le_rfl (by omega)]
        exact a i i.isLt
      · rw [← ih x j le_rfl (by omega) (by omega)]
        exact b j j.isLt
      · have ht := t.isLt
        have hmin := min_le_left x y
        have hmin' := min_le_right x y
        simpa only [← ih (x - (t.val + 1)) (y - (t.val + 1)) (by omega) (by omega) (by omega)]
          using d (t.val + 1) (by omega) (by omega) (by omega)
    · rintro ⟨a, b, d⟩
      refine ⟨fun i hi => ?_, fun j hj => ?_, fun t ht htx hty => ?_, fun h => Bool.noConfusion h⟩
      · change wythoffPassGrundy i y false ≠ k
        rw [ih i y (by omega) le_rfl (by omega)]; exact a ⟨i, hi⟩
      · change wythoffPassGrundy x j false ≠ k
        rw [ih x j le_rfl (by omega) (by omega)]; exact b ⟨j, hj⟩
      · have lt : t - 1 < min x y := lt_min (by omega) (by omega)
        have v := d ⟨t - 1, lt⟩
        simp only [show t - 1 + 1 = t by omega] at v
        change wythoffPassGrundy (x - t) (y - t) false ≠ k
        rw [ih _ _ (by omega) (by omega) (by omega)]; exact v
  obtain ⟨h, hl⟩ := corner_check ⟨x, hx⟩ ⟨y, hy⟩
  rw [eqn]
  apply le_antisymm (Nat.sInf_le (s := S) h)
  refine le_csInf ⟨_, h⟩ fun k hk => ?_
  by_contra! hlt
  exact hl ⟨k, hlt⟩ hk
termination_by x + y
decreasing_by omega

example : ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
    ((0 : ℤ) - v) ^ 2 + ((1 : ℤ) - w) ^ 2 ≤ 20 :=
  wythoffGrundy_one_near_zero 0 1 (corner_value 0 1 (by decide) (by decide))

example : ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
    ((2 : ℤ) - v) ^ 2 + ((2 : ℤ) - w) ^ 2 ≤ 20 :=
  wythoffGrundy_one_near_zero 2 2 (corner_value 2 2 (by decide) (by decide))

end MetaMathlibExt
