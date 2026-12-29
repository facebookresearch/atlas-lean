/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FoldedSlidingInterpolation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! # Two length-three blocks over the field of seven elements -/

namespace Cslib.CodingTheory.FoldedReedSolomonTests.Sliding

open Polynomial FoldedReedSolomon

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private def γ : Fˣ := Units.mk0 3 (by decide)
private abbrev hs : 1 ≤ 2 ∧ 2 ≤ 3 := by decide
private def starts (b : Fin 2) : Fˣ := γ ^ (3 * b.val)

private lemma order_γ : orderOf γ = 6 := by
  apply (orderOf_eq_iff (by decide)).2
  refine ⟨by decide, fun j hj hpos ↦ ?_⟩
  interval_cases j <;> decide

-- Five coefficients and four windows: even with just one extra coefficient, the tuple exists.
-- For the actual two-block encoding of X both blocks agree, so the interpolant annihilates X.
example : let y : Fin 2 → Fin 3 → F := foldedEncode γ starts X
    ∃ (a : F[X]) (A : Fin 2 → F[X]), (a ≠ 0 ∨ ∃ j, A j ≠ 0) ∧ WindowVanishes γ y hs a A ∧
      a + ∑ j : Fin 2, A j * X.comp (C ((γ : F) ^ j.val) * X) = 0 := by
  intro y
  obtain ⟨a, A, hn, ha, hA, hw⟩ := exists_window_interpolant γ y hs
    (k := 3) (D := 0) (by decide) (by decide)
  refine ⟨a, A, hn, hw, root_identity_of_block_agreement γ (by rw [order_γ]) y hs (by decide)
    a A ha hA hw X (by rw [degree_X]; decide) Finset.univ (by intros; rfl) (by decide)⟩

private noncomputable def a : F[X] := (X - C 1) * (X - C 3)
private noncomputable def A : Fin 2 → F[X] := ![0, 1]
private def y : Fin 2 → Fin 3 → F := ![![0, 0, 0], ![0, 6, 4]]

private lemma window_check : WindowVanishes γ y hs a A := by
  intro b r
  simp only [a, A, eval_mul, eval_sub, eval_X, eval_C, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_zero, eval_one, zero_mul, one_mul, zero_add]
  revert b r
  decide

-- Equality in the agreement threshold is insufficient. Here D=1, k=2; only block 0 agrees
-- with the zero message. Its two windows give two roots, but the residual has degree two.
example : WindowVanishes γ y hs a A ∧ a.degree ≤ 2 ∧ (∀ j, (A j).degree ≤ 1) ∧
    (foldedEncode γ starts (0 : F[X]) (0 : Fin 2) : Fin 3 → F) = y 0 ∧
    (foldedEncode γ starts (0 : F[X]) (1 : Fin 2) : Fin 3 → F) ≠ y 1 ∧
    a + (∑ j : Fin 2, A j * (0 : F[X]).comp (C ((γ : F) ^ j.val) * X)) ≠ 0 := by
  refine ⟨window_check, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, degree_mul, degree_X_sub_C]; decide
  · intro j; fin_cases j <;> simp [A]
  · funext j; simp [foldedEncode_apply, y]; fin_cases j <;> decide
  · intro h
    have hh := congrFun h (1 : Fin 3)
    exact (by decide : (0 : F) ≠ 6) (by simpa [foldedEncode_apply, y] using hh)
  · simpa only [a, zero_comp, mul_zero, Finset.sum_const_zero, add_zero] using
      (mul_ne_zero (X_sub_C_ne_zero (1 : F)) (X_sub_C_ne_zero (3 : F)))

-- Changing just the last symbol of the last block breaks the window starting at its offset 1.
example : ¬ WindowVanishes γ (![![0, 0, 0], ![0, 6, 5]] : Fin 2 → Fin 3 → F) hs a A := by
  intro h
  have hh := h 1 1
  simp only [a, A, eval_mul, eval_sub, eval_X, eval_C, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_zero, eval_one, zero_mul, one_mul, zero_add] at hh
  exact (by decide : ¬ (((γ : F) ^ (3*1+1) - 1) * ((γ : F) ^ (3*1+1) - 3) + 5 = 0)) hh

end Cslib.CodingTheory.FoldedReedSolomonTests.Sliding
