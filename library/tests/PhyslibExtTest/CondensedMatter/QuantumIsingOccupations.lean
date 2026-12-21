/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingOccupations

open scoped BigOperators

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
open PhyslibExt.CondensedMatter.QuantumIsingOccupations

-- Zero-energy two-site configuration, either boundary condition.
example (odd : Bool) (config : ZMod 2 → Bool) : occupationEnergy 0 0 odd config = 0 := by
  simp [occupationEnergy, bandEnergy, bandVector]

-- Odd chain: every fully occupied zero-energy configuration still has energy zero.
example (odd : Bool) : occupationEnergy 0 0 odd (fun _ : ZMod 3 => true) = 0 := by
  simp [occupationEnergy, bandEnergy, bandVector]

-- Decoupled positive field: the two-site vacuum energy is minus four.
example (odd : Bool) : occupationEnergy 0 2 odd (fun _ : ZMod 2 => false) = -4 := by
  norm_num [occupationEnergy, bandEnergy, bandVector]

-- The fully occupied positive-field state has the opposite energy.
example (odd : Bool) : occupationEnergy 0 2 odd (fun _ : ZMod 2 => true) = 4 := by
  norm_num [occupationEnergy, bandEnergy, bandVector]

-- Occupying only the zero label realizes a zero-energy level of the decoupled chain.
example (odd : Bool) :
    occupationEnergy 0 2 odd (fun k : ZMod 2 => decide (k = 0)) = 0 := by
  norm_num [occupationEnergy, bandEnergy, bandVector]

-- Negative field, odd length: the full canonical occupation energy is positive six.
example (odd : Bool) : occupationEnergy 0 (-2) odd (fun _ : ZMod 3 => true) = 6 := by
  norm_num [occupationEnergy, bandEnergy, bandVector]

-- The negative-field canonical vacuum has energy minus six.
example (odd : Bool) : occupationEnergy 0 (-2) odd (fun _ : ZMod 3 => false) = -6 := by
  norm_num [occupationEnergy, bandEnergy, bandVector]

-- Complete two-site degeneracy: the actual canonical Hamiltonian is the zero matrix.
example (odd : Bool) : (bogoliubovHamiltonian 0 0 odd : Operator 2) = 0 := by
  rw [bogoliubovHamiltonian_spectral_resolution]
  simp [occupationEnergy, bandEnergy, bandVector]

-- Complete three-site degeneracy also preserves the actual matrix statement.
example (odd : Bool) : (bogoliubovHamiltonian 0 0 odd : Operator 3) = 0 := by
  rw [bogoliubovHamiltonian_spectral_resolution]
  simp [occupationEnergy, bandEnergy, bandVector]

-- Equal zero energies retain distinct orthogonal configuration projections.
example (odd : Bool) :
    occupationEnergy 0 0 odd (fun _ : ZMod 3 => false) =
        occupationEnergy 0 0 odd (fun _ : ZMod 3 => true) ∧
      occupationProjector 0 0 odd Finset.univ (fun _ : ZMod 3 => false) *
        occupationProjector 0 0 odd Finset.univ (fun _ : ZMod 3 => true) = 0 := by
  constructor
  · simp [occupationEnergy, bandEnergy, bandVector]
  · apply occupationProjector_orthogonal
    intro he
    have hz := congrFun he (0 : ZMod 3)
    simp at hz

#print axioms number_idempotent
#print axioms number_hermitian
#print axioms modeFlip_involution
#print axioms number_commute
#print axioms modeFlip_number
#print axioms trace_modeFlip_conjugation
#print axioms selected_commute
#print axioms modeFlip_selected
#print axioms occupationProjector_trace
#print axioms occupationProjector_full_trace
#print axioms occupationProjector_idempotent
#print axioms occupationProjector_hermitian
#print axioms occupationProjector_full_ne_zero
#print axioms occupationProjector_orthogonal
#print axioms occupationProjector_full_rank
#print axioms occupationProjector_sum
#print axioms bogoliubovHamiltonian_occupationProjector
#print axioms bogoliubovHamiltonian_spectral_resolution
