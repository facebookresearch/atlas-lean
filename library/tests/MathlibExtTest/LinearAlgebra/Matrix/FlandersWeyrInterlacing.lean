/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FlandersWeyrInterlacing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module LinearMap Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.FlandersWeyrInterlacing

-- If the kernel on one side stops growing, the other side stops at most one step later.
example {K m n : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K) (k : ℕ)
    (h : ker (((B * A) ^ (k + 1)).mulVecLin) = ker (((B * A) ^ k).mulVecLin)) :
    ker (((A * B) ^ (k + 2)).mulVecLin) = ker (((A * B) ^ (k + 1)).mulVecLin) := by
  let a (j : ℕ) := finrank K (ker (((A * B) ^ j).mulVecLin))
  let b (j : ℕ) := finrank K (ker (((B * A) ^ j).mulVecLin))
  have hb : b (k + 1) = b k := congrArg (fun P : Submodule K (n → K) => finrank K P) h
  have hle : a (k + 2) - a (k + 1) ≤ b (k + 1) - b k :=
    (A.zero_weyr_interlacing_mul_comm B k).1
  have hd : a (k + 2) ≤ a (k + 1) := by omega
  symm; apply Submodule.eq_of_le_of_finrank_le _ hd
  rw [pow_succ' (A * B) (k + 1), mulVecLin_mul]
  exact ker_le_ker_comp _ _

private abbrev colA : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]
private abbrev rowB : Matrix (Fin 1) (Fin 2) ℚ := !![0, 1]

-- AB has a length-two nilpotent block; BA is zero on a line. The one-step bound is attained,
-- while the two products' Weyr increments at the *same* exponent two are different.
example :
    let a (j : ℕ) := finrank ℚ (ker (((colA * rowB) ^ j).mulVecLin))
    let b (j : ℕ) := finrank ℚ (ker (((rowB * colA) ^ j).mulVecLin))
    a 2 - a 1 = b 1 - b 0 ∧ a 2 - a 1 ≠ b 2 - b 1 := by
  intro a b
  have hBA : rowB * colA = 0 := by ext i j; fin_cases i; fin_cases j; norm_num [colA, rowB]
  have hs : (colA * rowB) ^ 2 = 0 := by
    rw [pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc rowB, hBA, Matrix.zero_mul, Matrix.mul_zero]
  have hproper : ker ((colA * rowB).mulVecLin) ≠ ⊤ := by
    intro hh
    have hx := DFunLike.congr_fun (LinearMap.ker_eq_top.mp hh) (![0, 1] : Fin 2 → ℚ)
    have h0 := congrFun hx 0
    change ((colA * rowB) *ᵥ ![0, 1]) 0 = 0 at h0
    norm_num [colA, rowB, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0
  let ν {ι : Type} [Fintype ι] (M : Matrix ι ι ℚ) := finrank ℚ (ker M.mulVecLin)
  have ha1' : ν (colA * rowB) < 2 := by
    calc ν (colA * rowB) < finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) :=
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hproper)
      _ = 2 := by simp
  have ha1 : a 1 < 2 := (congrArg ν (pow_one (colA * rowB))).trans_lt ha1'
  have νzero (n : ℕ) : ν (0 : Matrix (Fin n) (Fin n) ℚ) = n := by
    have hz : (0 : Matrix (Fin n) (Fin n) ℚ).mulVecLin = 0 := by ext; simp
    change finrank ℚ (ker ((0 : Matrix (Fin n) (Fin n) ℚ).mulVecLin)) = n
    rw [hz, LinearMap.ker_zero]; simp
  have ha2 : a 2 = 2 := (congrArg ν hs).trans (νzero 2)
  have hb0 : b 0 = 0 := by simp [b]
  have hb1 : b 1 = 1 := (congrArg ν ((pow_one _).trans hBA)).trans (νzero 1)
  have hb2 : b 2 = 1 := (congrArg ν (show (rowB * colA) ^ 2 = 0 by rw [hBA]; simp)).trans
    (νzero 1)
  have h := (colA.zero_weyr_interlacing_mul_comm rowB 0).1
  change a 2 - a 1 ≤ b 1 - b 0 at h
  omega

end MathlibExtTest.LinearAlgebra.Matrix.FlandersWeyrInterlacing
