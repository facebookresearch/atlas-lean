/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RationalOrphanLotInventory
import Mathlib.Tactic

-- At a miss factor with cube 1/2, 3- and 6-ticket lots agree, and
-- so do 2- and 8-ticket lots. Two exchanges of the first kind pay
-- for one of the second, preserving total tickets and all orphan counts.
example (q : ℝ) (eq : q ^ 3 = 1 / 2) :
    let H := fun k : ℕ => (k:ℝ)*(1-q)*q^(k-1)
    let P := fun p (z : ℝ) => 1-H p+H p*z
    3+3+8=6+6+(2:ℕ) ∧ ∀ z : ℝ,P 3 z*P 3 z*P 8 z=P 6 z*P 6 z*P 2 z := by
  intro H P; refine ⟨by decide,?_⟩; intro z
  have a : H 3=H 6 := by dsimp [H]; linear_combination -6*((1-q)*q^2)*eq
  have b : H 2=H 8 := by
    dsimp [H]; norm_num; linear_combination -8*((1-q)*q)*(q^3+1/2)*eq
  dsimp only [P]; rw [a,b]
