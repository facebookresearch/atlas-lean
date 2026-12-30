/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.CARTLymphoma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equilibria at and on both sides of the CAR T-cell threshold -/

open Domains.Biology.CARTLymphoma

-- At the empty state only the unit inflow remains.
example (a b c d e : ℝ) : vectorField a b c d e 0 = ![1, 0] := by
  simp [vectorField]

-- With loss equal to killing the zero-load root and the tumour-free state coincide.
example : vectorField 0 1 0 2 2 ![1 / 2, 0] = 0 := by
  apply (equilibrium_iff 0 1 0 2 2 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr
  norm_num

-- Below threshold, the quadratic is the negative of (L - 1)².
example (L : ℝ) (hL : 0 ≤ L) : vectorField 4 1 0 2 1 ![1, L] = 0 ↔ L = 1 := by
  have he := equilibrium_iff 4 1 0 2 1 1 L (by norm_num) (by norm_num) (by norm_num) hL
  dsimp only at he
  rw [he]
  norm_num
  constructor
  · intro h
    have hs : (L - 1) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · rintro rfl
    norm_num

-- Above threshold even with zero antigen-driven expansion a positive equilibrium remains.
example : vectorField 0 2 2 1 2 ![1 / 2, 1] = 0 := by
  apply (equilibrium_iff 0 2 2 1 2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr
  norm_num

-- In the upper real-root window even the larger algebraic load can be negative.
example : ¬ 0 ≤ (-(-5 : ℝ) - √(discrim (-4) (-5) (-1))) / (2 * -4) := by
  have h := (coexistence_roots 0 4 (-1) (by norm_num) (by norm_num)).2.2 (by norm_num [discrim])
  norm_num at h ⊢
  exact h.1
