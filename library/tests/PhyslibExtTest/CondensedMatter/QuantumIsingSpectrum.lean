/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingSpectrum
import Mathlib.Tactic.NormNum

namespace PhyslibExtTest.CondensedMatter.QuantumIsingSpectrum

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open PhyslibExt.CondensedMatter.QuantumIsingSpectrum

/-! Physical finite-chain energies and standard-only proof diagnostics. -/



private lemma sqrt_nine : Real.sqrt 9 = 3 := by
  have h := Real.sqrt_sq_eq_abs (3 : ℝ)
  norm_num at h
  exact h

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  have h := Real.sqrt_sq_eq_abs (2 : ℝ)
  norm_num at h
  exact h

private lemma sqrt_twentyfive : Real.sqrt 25 = 5 := by
  have h := Real.sqrt_sq_eq_abs (5 : ℝ)
  norm_num at h
  exact h

-- no-coupling
example : (spinHamiltonian 1 0 3).charpoly.roots = {-6, 6, 0, 0} := by
  rw [energy_roots]
  norm_num [energies, energyRadius]
  norm_num [sqrt_nine, sqrt_four, sqrt_twentyfive]

-- no-field
example : (spinHamiltonian 1 2 0).charpoly.roots = {-4, 4, -4, 4} := by
  rw [energy_roots]
  norm_num [energies, energyRadius]
  norm_num [sqrt_nine, sqrt_four, sqrt_twentyfive]

-- all-zero
example : (spinHamiltonian 1 0 0).charpoly.roots = {0, 0, 0, 0} := by
  rw [energy_roots]
  norm_num [energies, energyRadius]

-- mixed-couplings
example : (spinHamiltonian 1 3 4).charpoly.roots = {-10, 10, -6, 6} := by
  rw [energy_roots]
  norm_num [energies, energyRadius]
  norm_num [sqrt_nine, sqrt_four, sqrt_twentyfive]

-- negative-coupling
example : (spinHamiltonian 1 (-3) 4).charpoly.roots = {-10, 10, 6, -6} := by
  rw [energy_roots]
  norm_num [energies, energyRadius]
  norm_num [sqrt_nine, sqrt_four, sqrt_twentyfive]

-- actual-eigenvector
example : Module.End.HasEigenvalue (spinHamiltonian 1 3 4).toLin' (-10 : ℂ) := by
  rw [spin_hasEigenvalue_iff]
  norm_num [energyRadius]
  norm_num [sqrt_twentyfive]

-- no-spurious-energy
example : ¬ (5 : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 3 4) := by
  rw [spin_spectrum_iff]
  norm_num [energyRadius]
  norm_num [sqrt_twentyfive]

-- physical-ground-energy
example : IsLeast {E : ℝ | (E : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 (-3) 4)} (-10) := by
  have h := ground_energy (-3) 4
  norm_num [energyRadius] at h
  norm_num [sqrt_twentyfive] at h
  exact h

#print axioms parity_basis_even
#print axioms spin_hamiltonian_blocks
#print axioms evenBlock_charpoly
#print axioms oddBlock_charpoly
#print axioms spin_charpoly
#print axioms energyRadius_sq
#print axioms spin_charpoly_factor
#print axioms energy_roots
#print axioms spin_spectrum_iff
#print axioms spin_hasEigenvalue_iff
#print axioms real_spectrum_iff
#print axioms energyRadius_ge_abs
#print axioms ground_energy

end PhyslibExtTest.CondensedMatter.QuantumIsingSpectrum
