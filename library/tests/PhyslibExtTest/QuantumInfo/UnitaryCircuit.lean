/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QuantumGates.UnitaryCircuit
import CSLibExt.Computability.Complexity.QuantumGates.QFTInexpressibility
import PhyslibExt.QuantumInfo.UnitaryCircuit

/-! # Tests: exact operators, global phase, and induced channels -/

namespace PhyslibExtTest.QuantumInfo.UnitaryCircuit

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.Classes.UnitaryCircuit
open PhyslibExt.QuantumInfo.CircuitBridge
open scoped Matrix

#print axioms channel_eq_of_phaseEquivalent
#print axioms ofUnitary_encodedHadamard
#print axioms circuitChannel_eq_ofLegacy

private noncomputable def minusId : UnitaryCircuit 1 := ofGate (-1)

private theorem minusId_phase : minusId.PhaseEquivalent (skip 1) := by
  refine ⟨-1, by simp, ?_⟩
  simp [minusId]

-- Exact matrix equality is strictly finer than global-phase equivalence and channel equality.
example : minusId.matrix ≠ (skip 1).matrix := by
  intro h
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num [minusId] at hh

example : CPTPMap.ofUnitary minusId.eval = CPTPMap.ofUnitary (skip 1).eval :=
  channel_eq_of_phaseEquivalent minusId_phase

/-- Controlled `-I` and controlled `I` induce distinct channels: an off-diagonal entry between the
control sectors changes sign for only one of them. -/
example : CPTPMap.ofUnitary minusId.controlled.eval ≠
    CPTPMap.ofUnitary (skip 1).controlled.eval := by
  let a := qubitSplit 1 1 (0, 0)
  let b := qubitSplit 1 1 (0, 1)
  intro h
  let E : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single a b 1
  have he := congrArg (fun Λ : CPTPMap (Fin 4) (Fin 4) => Λ.map E a b) h
  change (minusId.controlled.matrix * E * minusId.controlled.matrixᴴ) a b =
    ((skip 1).controlled.matrix * E * (skip 1).controlled.matrixᴴ) a b at he
  have entry (U : Matrix (Fin 4) (Fin 4) ℂ) : (U * E * Uᴴ) a b = U a a * star (U b b) := by
    rw [Matrix.mul_apply]
    calc
      _ = (U * E) a b * Uᴴ b b := Finset.sum_eq_single b
        (fun j _ hj => by rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]) (by simp)
      _ = _ := by simp [E, Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
  rw [entry, entry] at he
  norm_num [a, b, matrix_controlled_apply, minusId] at he

-- Legacy Gaussian-rational Hadamard differs from mathematical Hadamard by a global phase:
-- their exact matrices differ, while their induced channels agree.
private noncomputable def legacyH0 : UnitaryCircuit 2 :=
  ofLegacy [embeddedGate omegaH 0 1] (fun g hg => by
    obtain rfl := List.mem_singleton.mp hg
    exact embeddedGate_wellFormed _ omegaH_unitary (by decide) (by decide) (by decide))

example : legacyH0.matrix ≠ (hadamardOn (n := 2) 0).matrix := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) h
  have hg := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0)
    (gateMatrix_embeddedGate_omegaH (N := 2) (p := 0) (q := 1) (by decide) (by decide) (by decide))
  rw [legacyH0, matrix_ofLegacy] at h00
  simp only [circuitMatrix, List.foldl_cons, List.foldl_nil, mul_one] at h00
  rw [hg] at h00
  have hH00 : (hadamardOn (n := 2) 0).matrix 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [hadamardOn, singleQubitGate, hadamard, qBit]
  have hS00 : singleQubitGate 2 0 hadamard 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [singleQubitGate, hadamard, qBit]
  simp only [Matrix.smul_apply, smul_eq_mul, hS00, hH00] at h00
  have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hexp : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 : Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) = 1 :=
      mul_right_cancel₀ hne (by simpa only [one_mul] using h00)
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using h1
  have him := congrArg Complex.im hexp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, zero_add, Complex.one_im, Real.sin_pi_div_four] at him
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

example : CPTPMap.ofUnitary legacyH0.eval = CPTPMap.ofUnitary (hadamardOn (n := 2) 0).eval :=
  ofUnitary_encodedHadamard (by decide) (by decide) (by decide)

end PhyslibExtTest.QuantumInfo.UnitaryCircuit
