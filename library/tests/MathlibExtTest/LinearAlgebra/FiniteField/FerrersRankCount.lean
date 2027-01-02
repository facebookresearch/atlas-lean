/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.FerrersRankCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private noncomputable abbrev N (p m : ℕ) [Fact p.Prime] {n : ℕ} (b : Fin n → ℕ) (r : ℕ) :=
  Nat.card {A : Matrix (Fin m) (Fin n) (ZMod p) // (∀ i j, b j ≤ i.val → A i j = 0) ∧ A.rank = r}

-- Haglund's three-square board in Definition 1, with heights (0,1,2).
private def b : Fin 3 → ℕ := Fin.val
private theorem small (p : ℕ) [Fact p.Prime] (r : ℕ) :
    N p 3 b r = ∑ S ∈ Finset.univ.powersetCard r, ∏ j : Fin 3,
      let d := (S.filter (· < j)).card
      if j ∈ S then p ^ b j - p ^ d else p ^ d := by
  have h := (natCard_ferrers_rank (ZMod p) 3 3 b (fun _ _ h => h) (fun j => j.isLt.le)).2.1 r
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

example : N 2 3 b 0 = 1 ∧ N 2 3 b 1 = 5 ∧ N 2 3 b 2 = 2 ∧ N 2 3 b 3 = 0 := by
  simp only [small]; decide
example : N 3 3 b 1 = 14 ∧ N 3 3 b 2 = 12 := by
  simp only [small]; decide

-- Appending a second column of the same height cannot raise the rank above one.
example : N 3 2 (Fin.snoc (fun _ : Fin 1 => 1) 1) 2 = 9 * N 3 2 (fun _ : Fin 1 => 1) 2 := by
  have h := (natCard_ferrers_rank (ZMod 3) 2 1 (fun _ => 1) monotone_const (by decide)).2.2
    1 (by decide) (by decide) 1
  rw [Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card] at h
  simp only [pow_one, Nat.sub_self, zero_mul, add_zero] at h
  exact h

example : N 2 0 (fun _ : Fin 0 => 0) 0 = 1 :=
  (natCard_ferrers_rank (ZMod 2) 0 0 (fun _ => 0) monotone_const (by decide)).1

-- The three free entries form a two-by-two upper triangle after deleting its zero row and column.
-- Rank two means both diagonal entries are nonzero; rank one means nonzero and determinant zero.
example : (Finset.univ.filter fun v : Fin 3 → ZMod 2 => v 0 * v 2 ≠ 0).card = 2 := by decide
example : (Finset.univ.filter fun v : Fin 3 → ZMod 2 => v ≠ 0 ∧ v 0 * v 2 = 0).card = 5 := by
  decide

end Matrix
