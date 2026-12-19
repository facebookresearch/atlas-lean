/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PartialSwapHomogenization
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open QubitHomogenization Matrix Complex
open scoped Matrix

namespace QubitHomogenizationExamples

-- No interaction leaves both marginals unchanged and gives coefficient one.
example (p : ℝ) (ξ ρ : MState (Fin 2)) :
    factor (Real.cos 0) (Real.sin 0) p = 1 ∧
      systemOutput 0 ξ ρ = ρ ∧ reservoirOutput 0 ξ ρ = ξ := by
  refine ⟨by simp [factor], MState.ext_m ?_, MState.ext_m ?_⟩
  · simpa using (collision_marginals 0 ξ ρ).1
  · simpa using (collision_marginals 0 ξ ρ).2

-- At a full swap all system inputs give the same system output, while the bath gets the input.
example (p : ℝ) (ξ ρ : MState (Fin 2)) :
    factor (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) p = 0 ∧
      systemOutput (Real.pi / 2) ξ ρ = ξ ∧ reservoirOutput (Real.pi / 2) ξ ρ = ρ := by
  refine ⟨by simp [factor], MState.ext_m ?_, MState.ext_m ?_⟩
  · simpa using (collision_marginals (Real.pi / 2) ξ ρ).1
  · simpa using (collision_marginals (Real.pi / 2) ξ ρ).2

-- Equal reservoir eigenvalues eliminate the rotation term at every angle.
example (θ : ℝ) : factor (Real.cos θ) (Real.sin θ) (1 / 2) = Real.cos θ ^ 2 := by
  norm_num [factor, Real.sqrt_sq_eq_abs, ← sq, sq_abs]

/-- The positive equal-amplitude superposition on the system. -/
private def plus : Ket (Fin 2) where
  vec _ := (Real.sqrt 2 : ℂ)⁻¹
  normalized' := by norm_num [Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

-- A noncommuting pair distinguishes the two commutator signs. Compare the coherences.
example :
    let ξ := MState.pure (Ket.basis (0 : Fin 2))
    let ρ := MState.pure plus
    (systemOutput (Real.pi / 4) ξ ρ).m 0 1 = (1 + I) / 4 ∧
      (reservoirOutput (Real.pi / 4) ξ ρ).m 0 1 = (1 - I) / 4 := by
  dsimp only
  constructor
  · rw [(collision_marginals ..).1]
    norm_num [MState.pure_apply, Ket.basis, Ket.apply, plus, Matrix.mul_apply,
      Fin.sum_univ_two, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
    ring_nf
    norm_num [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt]
    ring
  · rw [(collision_marginals ..).2]
    norm_num [MState.pure_apply, Ket.basis, Ket.apply, plus, Matrix.mul_apply,
      Fin.sum_univ_two, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
    ring_nf
    norm_num [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt]
    ring

end QubitHomogenizationExamples
