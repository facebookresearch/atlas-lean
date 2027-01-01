/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.MixedModulusBox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

example (a : ℤ) : ∃ x : Fin 1 → ℤ, x ≠ 0 ∧ (7 : ℤ) ∣ a * x 0 ∧ |(x 0 : ℝ)| ≤ 7 := by
  obtain ⟨x,hx,hd,hb,_⟩ := Int.exists_vector_mixed_congruence_box (m := 1) (n := 1)
    (fun _ _ ↦ a) (fun _ ↦ 7) (by decide) (fun _ ↦ 7) (by norm_num) 0 (by simp)
  exact ⟨x,hx,by simpa using hd 0,hb 0⟩

-- Equality case `2 * 2 * 2 = 8` of P. L. Clark, *Quadratic Forms over Global Fields*, §2.4,
-- Lemma 13, p. 7 (one row, modulus 8, distinguished coordinate 0). Bounds strict in all three
-- coordinates would leave no nonzero witness, e.g. for the row `(1, 2, 4)`.
example (a b c : ℤ) : ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ (8 : ℤ) ∣ a * x 0 + b * x 1 + c * x 2 ∧
    ∀ j, |(x j : ℝ)| ≤ 2 := by
  obtain ⟨x,hx,hd,hb,-⟩ := Int.exists_vector_mixed_congruence_box (fun (_ : Fin 1) => ![a,b,c])
    (fun _ => 8) (fun _ => by norm_num) (fun _ => 2) (fun _ => by norm_num) 0
    (by norm_num [Fin.prod_univ_three])
  exact ⟨x,hx,by simpa [Fin.sum_univ_three] using hd 0,hb⟩
