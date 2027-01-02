/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.PairLabels
import Mathlib.Tactic.NormNum

open Matrix MathlibExt.NumberTheory.BoundedTernary

-- The common square is 2I and the determinant of the commutator is 7.
example :
    let X : Bool → Matrix (Fin 2) (Fin 2) ℤ :=
      fun b => if b then !![1, 1; 1, -1] else !![0, 2; 1, 0]
    let Y : Bool → Matrix (Fin 2) (Fin 2) ℤ :=
      fun b => if b then !![2, -2; 1, -2] else !![1, 1; 1, -1]
    ∃ (L : Type) (f : Bool → L), Finite L ∧ Nat.card L ≤ 8 ∧
      ∀ i j, f i = f j → ∃ G : Matrix (Fin 2) (Fin 2) ℤ, G.det = 1 ∧
        X j * G = G * X i ∧ Y j * G = G * Y i := by
  intro X Y
  obtain ⟨L, f, hf, h, he⟩ := exists_pair_labels X Y false (n := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [X, Y, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two])
    ⟨1, 0, by decide⟩ (by decide)
  refine ⟨L, f, hf, h.trans ?_, he⟩
  change 2 * (7 : ℕ).divisors.card ^ 2 * 1 ≤ 8
  rw [Nat.Prime.divisors (by decide : Nat.Prime 7)]
  decide
