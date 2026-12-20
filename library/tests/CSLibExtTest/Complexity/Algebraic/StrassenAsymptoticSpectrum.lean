/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.Algebraic.StrassenAsymptoticSpectrum
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

/-! # Tests for the spectrum and subrank of diagonal tensors -/

open scoped NNReal
open Cslib.Complexity.Algebraic.AsymptoticSpectrum

example : (strassenAsymptoticSpectrum ℚ).subrank (diagonalTensor ℚ 0) = 0 :=
  (strassenAsymptoticSpectrum ℚ).subrank_diagonal 0

example : (strassenAsymptoticSpectrum ℚ).subrank (diagonalTensor ℚ 3) = 3 :=
  (strassenAsymptoticSpectrum ℚ).subrank_diagonal 3

-- A spectral point sends a direct sum of two diagonals to the sum of their sizes.
example (f : FiniteTensor ℚ → ℝ≥0) (hf : f ∈ (strassenAsymptoticSpectrum ℚ).spectrum) :
    f (tensorDirectSum (diagonalTensor ℚ 2) (diagonalTensor ℚ 3)) = 5 := by
  obtain ⟨_, _, _, hsum, hdiag⟩ := ((strassenAsymptoticSpectrum ℚ).spectrum_spec f).1 hf
  rw [hsum, hdiag, hdiag]
  norm_num

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open Filter

-- Every positive power of the empty diagonal has empty first index set, hence rank zero.
example : (strassenAsymptoticSpectrum ℚ).asymptoticRank (diagonalTensor ℚ 0) = 0 := by
  let T := diagonalTensor ℚ 0
  have hr (n : ℕ) : tensorRank (tensorPower T (n + 1)).value = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply trilinearRank_le
    refine ⟨[], by simp, fun i ↦ ?_⟩
    have hdim : (tensorPower T (n + 1)).leftDim = 0 := by
      change (tensorPower T n).leftDim * 0 = 0
      exact Nat.mul_zero _
    exact Fin.elim0 (Fin.cast hdim i)
  apply Subtype.ext
  apply tendsto_nhds_unique ((strassenAsymptoticSpectrum ℚ).asymptoticRank_spec T)
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr
  intro n
  rw [hr, Nat.cast_zero]
  exact (Real.zero_rpow (by positivity : 1 / ((n + 1 : ℕ) : ℝ) ≠ 0)).symm

#print axioms Cslib.Complexity.Algebraic.AsymptoticSpectrum.strassenAsymptoticSpectrum
#print axioms Cslib.Complexity.Algebraic.AsymptoticSpectrum.AsymptoticSpectrumData.subrank_diagonal
#lint only unusedArguments in CSLibExt.Complexity.Algebraic.StrassenAsymptoticSpectrum
