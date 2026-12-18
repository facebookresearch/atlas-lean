/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerDuality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Self-duality, the repetition boundary, and a ternary instance -/

open Cslib.CodingTheory Cslib.CodingTheory.ReedMuller MvPolynomial

-- The binary affine evaluation code on eight points is self-dual.
example : LinearCode.dual (code (ZMod 2) (Fin 3) 1) = code (ZMod 2) (Fin 3) 1 := by
  simpa [ZMod.card] using dual_code (ZMod 2) (Fin 3) (r := 1) (by simp [ZMod.card])

-- At order m−1, the dual consists exactly of the constant words.
example (m : ℕ) (hm : 0 < m) (w : (Fin m → ZMod 2) → ZMod 2) :
    w ∈ LinearCode.dual (code (ZMod 2) (Fin m) (m-1)) ↔ ∃ b, ∀ x, w x = b := by
  have h := dual_code (ZMod 2) (Fin m) (r := m-1) (by simp [ZMod.card]; omega)
  simp only [Fintype.card_fin, ZMod.card, Nat.reduceSub, Nat.mul_one] at h
  rw [show m - (m-1) - 1 = 0 by omega] at h
  rw [h, mem_code_iff]; constructor
  · rintro ⟨p, hp, he⟩
    have hconst := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
    refine ⟨p.coeff 0, fun x ↦ ?_⟩
    exact (he x).symm.trans (congrArg (eval x) hconst |>.trans (eval_C _))
  · rintro ⟨b, hb⟩; exact ⟨C b, by simp, fun x ↦ (eval_C b).trans (hb x).symm⟩

-- For q=3 and m=2 the complement of order one is order two, not order zero.
example : LinearCode.dual (code (ZMod 3) (Fin 2) 1) = code (ZMod 3) (Fin 2) 2 := by
  simpa [ZMod.card] using dual_code (ZMod 3) (Fin 2) (r := 1) (by norm_num [ZMod.card])
