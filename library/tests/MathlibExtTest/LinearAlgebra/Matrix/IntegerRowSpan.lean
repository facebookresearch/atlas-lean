/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.IntegerRowSpan
import Mathlib.Tactic

/-!
# The real row space of an integer matrix: the multiplication table and the identity matrix

The rows of the infinite multiplication table span a finite-dimensional space, since any two of its
columns are proportional. The infinite identity matrix does not satisfy the hypothesis on the
columns for any number of columns.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.IntegerRowSpan

private theorem finiteDimensional_multiplicationTable :
    FiniteDimensional ℝ
      (Submodule.span ℝ (Set.range fun (x : ℕ) (l : ℕ) ↦ (((x : ℤ) * l : ℤ) : ℝ))) := by
  refine Matrix.finiteDimensional_span_range_intCast (k := ℚ) (n := 2) _ fun l ↦ ?_
  rcases eq_or_ne (l 0) 0 with h | h
  · exact ⟨![1, 0], by simp, fun x ↦ by simp [Fin.sum_univ_two, h]⟩
  · refine ⟨![l 1, -l 0], fun h0 ↦ h ?_, fun x ↦ ?_⟩
    · simpa using congrFun h0 1
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring

private theorem identity_columns_independent (n : ℕ) :
    ∃ l : Fin n → ℕ, ∀ c : Fin n → ℚ,
      (∀ x : ℕ, ∑ j, c j * ((if x = l j then 1 else 0 : ℤ) : ℚ) = 0) → c = 0 := by
  refine ⟨Fin.val, fun c h ↦ funext fun i ↦ ?_⟩
  have := h i
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.val_inj, hj.symm]) (by simp)] at this
  simpa using this

end MathlibExtTest.LinearAlgebra.Matrix.IntegerRowSpan
