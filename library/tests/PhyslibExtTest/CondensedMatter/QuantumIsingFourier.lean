/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingFourier
import Mathlib.Tactic.NormNum

/-!
# Physics checks for the quantum Ising Fourier modes

Periodic two-site modes are self-inverse, whereas antiperiodic two-site modes pair
with each other. At three sites the antiperiodic mode with label `1` is self-inverse;
this extra case matters when extending paired-block diagonalization to odd lengths.
The translation phases verify the physical momentum convention. The last examples
check the one-site self-bond and the actual spin-to-momentum parity projection.
-/

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open PhyslibExt.CondensedMatter.QuantumIsingFourier

example : partner true (0 : ZMod 2) = 0 ∧ partner true (1 : ZMod 2) = 1 := by decide

example : partner false (0 : ZMod 2) = 1 ∧ partner false (1 : ZMod 2) = 0 := by decide

example : partner true (1 : ZMod 3) = 2 ∧ partner false (1 : ZMod 3) = 1 := by decide

example : modePhase true (0 : ZMod 2) = 1 := by
  simp [modePhase, boundaryTwist, AddChar.map_zero_eq_one]

example : modePhase true (1 : ZMod 2) = -1 := by
  simp only [modePhase, boundaryTwist, ↓reduceIte, Circle.coe_one, one_mul]
  rw [← Int.cast_one, ZMod.stdAddChar_coe]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) / (2 : ℂ) =
      (Real.pi : ℂ) * Complex.I := by ring
  norm_num only [Int.cast_one, Nat.cast_ofNat]
  rw [h, Complex.exp_pi_mul_I]

example : modePhase false (0 : ZMod 2) = Complex.I := by
  simp only [modePhase, boundaryTwist, Bool.false_eq_true, ↓reduceIte,
    AddChar.map_zero_eq_one, mul_one, Circle.coe_exp]
  rw [Complex.exp_mul_I]
  norm_num

example : modePhase false (1 : ZMod 2) = -Complex.I := by
  have hzero : modePhase false (0 : ZMod 2) = Complex.I := by
    simp only [modePhase, boundaryTwist, Bool.false_eq_true, ↓reduceIte,
      AddChar.map_zero_eq_one, mul_one, Circle.coe_exp]
    rw [Complex.exp_mul_I]
    norm_num
  have hp : partner false (0 : ZMod 2) = 1 := by decide
  rw [← hp, modePhase_partner, hzero, Complex.inv_I]

example : spinHamiltonian 0 2 3 = -(2 : ℂ) • (1 : Operator 1) - (3 : ℂ) • spinZ 0 := by
  simpa using spin_hamiltonian_one_site 2 3

example (odd : Bool) : spinHamiltonian 1 3 4 * parityProjector 2 odd =
    momentumHamiltonian 1 3 4 odd * parityProjector 2 odd := by
  exact spin_hamiltonian_fourier 1 (by omega) 3 4 odd

example (odd : Bool) : spinHamiltonian 2 (-3) 4 * parityProjector 3 odd =
    momentumHamiltonian 2 (-3) 4 odd * parityProjector 3 odd := by
  exact spin_hamiltonian_fourier 2 (by omega) (-3) 4 odd

#print axioms inverse_fourier
#print axioms fourier_annihilation_creation_car
#print axioms fourier_annihilation_car
#print axioms fourier_creation_car
#print axioms boundaryTwist_pow
#print axioms coefficient_column_orthogonality
#print axioms total_occupation_fourier
#print axioms field_hamiltonian_fourier
#print axioms fourier_translation
#print axioms hopping_fourier
#print axioms pairing_fourier
#print axioms sector_hamiltonian_fourier
#print axioms spin_hamiltonian_fourier
#print axioms spin_hamiltonian_one_site
