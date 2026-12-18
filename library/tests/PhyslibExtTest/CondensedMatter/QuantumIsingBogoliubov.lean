/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
import Mathlib.Tactic.NormNum

/-!
# Physics checks for the quantum Ising Bogoliubov operators

The critical zero-energy mode and the negative-real-axis chart retain canonical
operators. Negative coupling, the antiperiodic two-site pair and the extra odd-length
self-inverse mode are checked explicitly. The final examples compare the actual
two- and three-site spin Hamiltonians with canonical occupations on either physical parity.
-/

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open PhyslibExt.CondensedMatter.QuantumIsingFourier
open PhyslibExt.CondensedMatter.QuantumIsingBogoliubov

example (k : ZMod 2) : bandEnergy 0 0 false k = 0 ∧ bandEnergy 1 1 true (0 : ZMod 2) = 0 := by
  simp [bandEnergy, bandVector, modePhase, boundaryTwist, AddChar.map_zero_eq_one]

example : mixingCos 1 1 true (0 : ZMod 2) = 1 ∧ mixingSin 1 1 true (0 : ZMod 2) = 0 := by
  simp [mixingCos, mixingSin, bandVector, modePhase, boundaryTwist, AddChar.map_zero_eq_one]

example : mixingCos 1 0 true (0 : ZMod 2) = 0 ∧ mixingSin 1 0 true (0 : ZMod 2) = 1 := by
  norm_num [mixingCos, mixingSin, bandVector, modePhase, boundaryTwist,
    AddChar.map_zero_eq_one, Complex.arg]

example : bogoliubovAnnihilation 1 0 true (0 : ZMod 2) =
    (-Complex.I) • fourierCreation (boundaryTwist 2 true) (0 : ZMod 2) := by
  norm_num [bogoliubovAnnihilation, mixingCos, mixingSin, bandVector, modePhase,
    boundaryTwist, AddChar.map_zero_eq_one, Complex.arg, partner]

example : mixingCos (-1) 0 true (0 : ZMod 2) = 1 ∧ mixingSin (-1) 0 true (0 : ZMod 2) = 0 := by
  norm_num [mixingCos, mixingSin, bandVector, modePhase, boundaryTwist,
    AddChar.map_zero_eq_one, Complex.arg]

example : bandEnergy (-3) 4 true (0 : ZMod 2) = 14 := by
  rw [bandEnergy_eq]
  have h49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
  norm_num [modePhase, boundaryTwist, AddChar.map_zero_eq_one, h49]

example : bogoliubovAnnihilation 3 4 false (0 : ZMod 2) *
      (bogoliubovAnnihilation 3 4 false (1 : ZMod 2)).conjTranspose +
    (bogoliubovAnnihilation 3 4 false (1 : ZMod 2)).conjTranspose *
      bogoliubovAnnihilation 3 4 false (0 : ZMod 2) = 0 := by
  simpa using bogoliubov_all_car 3 4 false (0 : ZMod 2) (1 : ZMod 2)

example : partner false (1 : ZMod 3) = 1 ∧
    bogoliubovAnnihilation (-3) 4 false (1 : ZMod 3) *
      bogoliubovAnnihilation (-3) 4 false (1 : ZMod 3) = 0 := by
  exact ⟨by decide, bogoliubov_nilpotent (-3) 4 false (1 : ZMod 3)⟩

example (odd : Bool) : spinHamiltonian 1 3 4 * parityProjector 2 odd =
    bogoliubovHamiltonian (N := 2) 3 4 odd * parityProjector 2 odd := by
  exact spin_hamiltonian_bogoliubov 1 (by omega) 3 4 odd

example (odd : Bool) : spinHamiltonian 2 (-3) 4 * parityProjector 3 odd =
    bogoliubovHamiltonian (N := 3) (-3) 4 odd * parityProjector 3 odd := by
  exact spin_hamiltonian_bogoliubov 2 (by omega) (-3) 4 odd

#print axioms mixing_normalization
#print axioms energy_cos_coordinate
#print axioms energy_sin_coordinate
#print axioms bandEnergy_eq
#print axioms bogoliubov_all_car
#print axioms bogoliubov_all_anticommute
#print axioms bogoliubov_all_creation_car
#print axioms bogoliubov_nilpotent
#print axioms bogoliubov_pair_car
#print axioms paired_occupation_energy
#print axioms sum_paired_hamiltonian
#print axioms sum_paired_occupation
#print axioms momentum_hamiltonian_bogoliubov
#print axioms sector_hamiltonian_bogoliubov
#print axioms spin_hamiltonian_bogoliubov
#print axioms bandEnergy_sq
