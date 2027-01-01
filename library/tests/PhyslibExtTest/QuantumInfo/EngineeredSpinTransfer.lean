/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.EngineeredSpinTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open EngineeredSpinTransfer Complex Matrix
open scoped Matrix

namespace EngineeredSpinTransferExamples

-- Four sites do not give a uniform chain: the central coupling is 1, the two others √3/2.
example : hamiltonian 3 0 1 = (Real.sqrt 3 / 2 : ℝ) ∧ hamiltonian 3 1 2 = 1 ∧
    hamiltonian 3 2 3 = (Real.sqrt 3 / 2 : ℝ) ∧ hamiltonian 3 0 2 = 0 := by
  norm_num [hamiltonian, coupling, Matrix.of_apply, Nat.cast_ofNat, Real.sqrt_eq_iff_eq_sq]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

-- A non-perfect transfer time checks the magnitude as well as the phase. Three hops give +i/8.
example : propagator 3 (Real.pi / 3) 3 0 = Complex.I / 8 := by
  change propagator 3 (Real.pi / 3) (Fin.last 3) 0 = _
  rw [endpoint_amplitude, show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  norm_num [pow_succ, Complex.ext_iff]

-- Reflection sends an interior site to a different interior site, not to either endpoint.
example : propagator 3 Real.pi 2 1 = Complex.I ∧ propagator 3 Real.pi 1 1 = 0 := by
  rw [mirror_at_pi]; norm_num [Matrix.smul_apply, Fin.rev, Complex.ext_iff, pow_succ]

-- Reflection preserves the relative phase between the two possible excitation sites.
example : let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    (propagator 3 Real.pi) *ᵥ ![c, 0, Complex.I * c, 0] = ![0, -c, 0, Complex.I * c] := by
  intro c; rw [mirror_at_pi]; ext i; fin_cases i <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.smul_apply, Fin.rev, pow_succ,
      mul_assoc, ← mul_assoc Complex.I Complex.I]

-- With no links there is a single site, whose complex amplitude remains one for all times.
example (t : ℝ) : propagator 0 t 0 0 = 1 := by
  have h := endpoint_amplitude 0 t
  rw [pow_zero] at h
  exact h

end EngineeredSpinTransferExamples
