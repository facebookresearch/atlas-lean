/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.TracelessHermitianCommutator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Tests for traceless Hermitian matrices as commutators -/

open Matrix MathlibExt.QuantumInformation.Finite
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.QuantumInformation.Finite.TracelessHermitianCommutator

local notation "σx" => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
local notation "σy" => (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)
local notation "σz" => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)

-- The theorem's bound is `0` for `d = 0`, where every matrix is empty.
example (H : Matrix (Fin 0) (Fin 0) ℂ) :
    ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((((0 : ℕ) : ℝ) - 1) / 2) * Real.sqrt ‖H‖ = 0 := by
  norm_num

-- The theorem's bound is `0` for `d = 1`, whatever `H` is.
example (H : Matrix (Fin 1) (Fin 1) ℂ) :
    ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((((1 : ℕ) : ℝ) - 1) / 2) * Real.sqrt ‖H‖ = 0 := by
  norm_num

-- The theorem's bound is `0` for `H = 0`, in every dimension `d`.
example (d : ℕ) : (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d : ℝ) - 1) / 2) *
    Real.sqrt ‖(0 : Matrix (Fin d) (Fin d) ℂ)‖ = 0 := by
  simp

-- For `H = σz`, which is traceless, Hermitian and of operator norm one, the theorem gives Hermitian
-- `F` and `G` with `F * G - G * F = i • σz`, which do not commute, and with both norms at most
-- `2 ^ (1 / 4) * √(1 / 2)`.
example : ∃ F G : Matrix (Fin 2) (Fin 2) ℂ, F.IsHermitian ∧ G.IsHermitian ∧
    F * G - G * F = Complex.I • σz ∧ F * G ≠ G * F ∧
    ‖F‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (1 / 2) ∧
    ‖G‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (1 / 2) := by
  have hH : IsHermitian σz := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have htr : trace σz = 0 := by
    simp
  have hdiag : σz = diagonal ![1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hn : ‖σz‖ = 1 := by
    rw [hdiag, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, -1] : Fin 2 → ℂ) 0
  have hval : ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((((2 : ℕ) : ℝ) - 1) / 2) *
      Real.sqrt ‖σz‖ = (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (1 / 2) := by
    rw [hn]
    norm_num
  obtain ⟨F, G, hF, hG, -, -, hc, hnF, hnG⟩ := exists_isHermitian_commutator_eq_I_smul σz hH htr
  refine ⟨F, G, hF, hG, hc, fun h => ?_, hnF.trans_eq hval, hnG.trans_eq hval⟩
  have h00 := congrArg (· 0 0) hc
  simp [h] at h00
  exact Complex.I_ne_zero h00.symm

-- `σx` and `σy` satisfy every clause of the theorem's conclusion for `d = 2` and `H = 2 σz`: both
-- are Hermitian and traceless, `σx * σy - σy * σx = i • (2 σz)`, and both norms are at most the
-- bound.
example : IsHermitian σx ∧ IsHermitian σy ∧ trace σx = 0 ∧ trace σy = 0 ∧
    σx * σy - σy * σx = Complex.I • ((2 : ℂ) • σz) ∧
    ‖σx‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((2 : ℕ) - 1) / 2) * Real.sqrt ‖(2 : ℂ) • σz‖ ∧
    ‖σy‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((2 : ℕ) - 1) / 2) *
      Real.sqrt ‖(2 : ℂ) • σz‖ := by
  have hdiag : (2 : ℂ) • σz = diagonal ![2, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hn2 : ‖(2 : ℂ) • σz‖ = 2 := by
    rw [hdiag, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i => ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![2, -2] : Fin 2 → ℂ) 0
  have hbound : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((2 : ℕ) - 1) / 2) *
      Real.sqrt ‖(2 : ℂ) • σz‖ := by
    rw [hn2, mul_assoc, ← Real.sqrt_mul (by norm_num)]
    norm_num
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hux : σx ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have huy : σy ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, by simp, by simp, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [CStarRing.norm_of_mem_unitary hux]
    exact hbound
  · rw [CStarRing.norm_of_mem_unitary huy]
    exact hbound

end MathlibExtTest.QuantumInformation.Finite.TracelessHermitianCommutator
