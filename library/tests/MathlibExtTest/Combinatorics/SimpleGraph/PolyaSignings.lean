/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PolyaSignings
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Matrix Equiv Equiv.Perm SimpleGraph.Polya Finset

private abbrev full (n : ℕ) : Fin n → Fin n → Prop := fun _ _ => True
private def bits (e : Fin 2 × Fin 2) : ZMod 2 := if e = (1, 0) then 1 else 0
private lemma two : (table (full 2) (fun _ _ => (1 : ℤ))).permanent = 2 := by
  rw [show (table (full 2) fun _ _ => (1 : ℤ)).permanent = ((matchings (full 2)).card : ℤ) from
    MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card _]
  simp [matchings, full, Fintype.card_perm]
private lemma coherent : ∀ m ∈ matchings (full 2), term (signing bits) m = 1 := by
  apply (det_iff (full 2) (signing bits) 1).mp
  rw [two, Matrix.det_fin_two]; decide +kernel

-- The square needs an odd number of negative signs: here one suffices and two fail.
-- Its weighted permanent is 14+15.
example :
    (table (full 2) (!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℤ)).permanent = 29 := by
  let W : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 5, 7]
  have eq := weighted (full 2) (signing bits) W 1 coherent
  have val : (table (full 2) (fun i j => ((signing bits i j : ℤ):ℤ) * W i j)).det = 29 := by
    rw [det_fin_two]; decide +kernel
  simp only [Int.cast_id, Units.val_one, one_mul] at eq
  exact eq.symm.trans val
example : equations (full 2) 1 *ᵥ bits = parity (full 2) 1 := by
  have fit : (1 : Perm (Fin 2)) ∈ matchings (full 2) := by simp [matchings, full]
  apply (binary_test (full 2) 1 fit bits).mpr
  rw [coherent _ fit]; exact (det_iff _ _ _).mpr coherent
example : ¬((table (full 2) (fun _ _ => (1 : ℤ))).det =
    (table (full 2) (fun _ _ => (1 : ℤ))).permanent) := by
  rw [two, det_fin_two]; decide +kernel

-- Rows and columns 0,1 span a four-cycle. The surviving row/column pair (2,2) is absent.
-- There is still a perfect matching, and an all-positive signing works up to sign.
private abbrev B (i j : Fin 3) : Prop := (i < 2 ∧ j < 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
private abbrev sw : Perm (Fin 3) := swap 0 1
example : ¬Central B 1 sw := by
  rintro ⟨_, _, q, ok⟩
  let j : {x // x ∉ sw.support} := ⟨2, by decide +kernel⟩
  have val : (q j).val = 2 := by
    have neq := (q j).prop; revert neq; generalize (q j).val = i; fin_cases i <;> decide +kernel
  have z := ok j; change B (q j).val 2 at z; rw [val] at z; exact (by decide : ¬ B 2 2) z
example : |(table B fun _ _ => (1 : ℤ)).det| = (table B fun _ _ => (1 : ℤ)).permanent := by
  rw [show (table B fun _ _ => (1 : ℤ)).permanent = ((matchings B).card : ℤ) from
    MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card _]
  have uniqueM : matchings B = {swap 1 2} := by
    ext m; simp only [matchings, mem_filter, mem_univ, true_and, mem_singleton]; constructor
    · intro all
      have m2 : m 2 = 1 := (by decide : ∀ i : Fin 3, B i 2 → i = 1) _ (all 2)
      obtain ⟨j, eq⟩ := m.surjective 2
      have hj := all j; rw [eq] at hj
      have j1 : j = 1 := (by decide : ∀ x : Fin 3, B 2 x → x = 1) _ hj
      have m1 : m 1 = 2 := j1 ▸ eq
      have n1 := m.injective.ne (by decide : (0 : Fin 3) ≠ 2)
      have n2 := m.injective.ne (by decide : (0 : Fin 3) ≠ 1)
      rw [m2] at n1; rw [m1] at n2
      have m0 : m 0 = 0 := (by decide : ∀ i : Fin 3, i ≠ 1 → i ≠ 2 → i = 0) _ n1 n2
      apply Equiv.ext; intro i; fin_cases i <;> first | exact m0 | exact m1 | exact m2
    · rintro rfl; decide +kernel
  rw [uniqueM, card_singleton, det_fin_three]; decide +kernel

-- K_{3,3}: each of its nine edges occurs in exactly two of the six matchings, but
-- the three transpositions give their permutation signs a negative product.
private def six : Fin 6 → Perm (Fin 3) :=
  ![1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1]
private lemma noK33 (s : Fin 3 → Fin 3 → ℤˣ) :
    |(table (full 3) (fun i j => (s i j : ℤ))).det| ≠
      (table (full 3) (fun _ _ => (1 : ℤ))).permanent := by
  apply even_cover (full 3) s six
  · intro k; simp [matchings, full]
  · exact ⟨3, rfl⟩
  · intro i j; refine ⟨1, ?_⟩; fin_cases i <;> fin_cases j <;> decide +kernel
  · simp [six, Fin.prod_univ_succ, sign_swap (by decide : (0 : Fin 3) ≠ 1),
      sign_swap (by decide : (0 : Fin 3) ≠ 2), sign_swap (by decide : (1 : Fin 3) ≠ 2)]
open Classical in
example : ∃ y : Exchanges (full 3) 1 → ZMod 2, y ᵥ* equations (full 3) 1 = 0 ∧
    y ⬝ᵥ parity (full 3) 1 = 1 := by
  have fit : (1 : Perm (Fin 3)) ∈ matchings (full 3) := by simp [matchings, full]
  exact (obstruction (full 3) 1 fit).mp (by rintro ⟨s, h⟩; exact noK33 s h)

-- The one negative edge makes three forward edges in the standard direction around this square.
example : forwardCount (signing bits) 1 (swap (0 : Fin 2) 1) = 3 := by decide +kernel

-- On an empty support of positive order the signed determinant and unsigned permanent vanish.
example (s : Fin 2 → Fin 2 → ℤˣ) :
    |(table (fun _ _ : Fin 2 => False) (fun i j => (s i j : ℤ))).det| = 0 := by
  rw [det_fin_two]; simp [table]
