/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.MeasureOnceQFA
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for measure-once quantum finite automata with rational entries

There is an automaton with every positive number of states and none without states. A three-state
automaton that starts in state `0`, accepts in state `2`, swaps states `0` and `1` on its first
letter and states `1` and `2` on its second letter tells the two orders of the letters apart. The
value is the squared Euclidean norm of a complex vector, and the letter matrices are unitary over
the complex numbers.
-/

namespace CSLibExtTest.TheoryOfComputation.MeasureOnceQFA

open Cslib.Automata Cslib.Automata.MeasureOnceQFA
open scoped Matrix

example (k n : ℕ) (hn : 0 < n) : Nonempty (MeasureOnceQFA k n) :=
  ⟨{ step := fun _ ↦ 1
     initial := Pi.single ⟨0, hn⟩ 1
     accepting := 1
     initial_norm := by simp
     accepting_projection := .one _ }⟩

example (k : ℕ) : IsEmpty (MeasureOnceQFA k 0) :=
  ⟨fun A ↦ by simpa using A.initial_norm⟩

/-! ### A three-state automaton that swaps states -/

private def swaps : MeasureOnceQFA 2 3 where
  step := ![⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]⟩,
    ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 0], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]⟩]
  initial := ![1, 0, 0]
  accepting := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  initial_norm := by simp
  accepting_projection := by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp

example : swaps.value [] = 0 := by
  simp [value, swaps, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

example : swaps.value [0, 1] = 1 := by
  simp [value, swaps, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

example : swaps.value [1, 0] = 0 := by
  simp [value, swaps, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

example : swaps.code =
    ([[[(0, 1), (1, 1), (0, 1)], [(1, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (1, 1)]],
        [[(1, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (1, 1)], [(0, 1), (1, 1), (0, 1)]]],
      [(1, 1), (0, 1), (0, 1)],
      [[(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (1, 1)]]) := by
  simp [MeasureOnceQFA.code, swaps, List.ofFn_succ]

/-! ### Comparison with complex matrices and the Euclidean norm -/

example {k n : ℕ} (A : MeasureOnceQFA k n) (w : List (Fin k)) :
    ((A.value w : ℚ) : ℝ) = ‖WithLp.toLp 2 fun i ↦ ((A.initial ᵥ*
      ((w.map fun a ↦ (A.step a).val).prod * A.accepting)) i : ℂ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [value, dotProduct, pow_two]

example {k n : ℕ} (A : MeasureOnceQFA k n) (a : Fin k) :
    (A.step a).val.map (Rat.cast : ℚ → ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ ↦ M.map (Rat.castHom ℂ))
    (Matrix.mem_unitaryGroup_iff.mp (A.step a).2)
  have hone : (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℂ) = 1 := by simp
  have hstar : (star (A.step a).val).map (Rat.castHom ℂ) =
      star ((A.step a).val.map (Rat.cast : ℚ → ℂ)) := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]
  simp only [Matrix.map_mul] at h
  rw [hone, hstar] at h
  exact Matrix.mem_unitaryGroup_iff.mpr h

end CSLibExtTest.TheoryOfComputation.MeasureOnceQFA
