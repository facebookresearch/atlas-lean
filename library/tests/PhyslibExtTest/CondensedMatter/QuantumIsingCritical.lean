/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingCritical
import PhyslibExt.CondensedMatter.QuantumIsingSpectrum

open scoped BigOperators
open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
  PhyslibExt.CondensedMatter.QuantumIsingSpectrum
  PhyslibExt.CondensedMatter.QuantumIsingCritical
  PhyslibExt.CondensedMatter.QuantumIsingOccupations

namespace PhyslibExtTest.CondensedMatter.QuantumIsingCritical

/-- Compare the critical ground formula with the independent actual two-site spectrum. -/
lemma two_site_ground_independent :
    IsLeast {E : ℝ | (E : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 1 1)}
      (-2 / Real.sin (halfAngle 2)) := by
  have ha : halfAngle 2 = Real.pi / 4 := by unfold halfAngle; norm_num
  have hs : Real.sin (halfAngle 2) = Real.sqrt 2 / 2 := by
    rw [ha, Real.sin_pi_div_four]
  have h0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have he : -2 / Real.sin (halfAngle 2) = -2 * Real.sqrt 2 := by
    rw [hs]
    field_simp [h0]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he]
  have h := ground_energy 1 1
  norm_num [energyRadius] at h
  simpa only [neg_mul] using h

/-- The critical periodic minimum agrees with an independently evaluated odd two-site block. -/
lemma two_site_periodic_independent :
    occupationEnergy (N := 2) 1 1 true periodicZeroOccupation = -2 ∧
      (oddBlock 1).mulVec ![(1 : ℂ), 1] = (-2 : ℂ) • ![(1 : ℂ), 1] := by
  constructor
  · rw [periodicZeroOccupation_energy 1 (by norm_num)]
    have ha : halfAngle 2 = Real.pi / 4 := by unfold halfAngle; norm_num
    rw [ha, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h0]
  · ext i
    fin_cases i <;>
      norm_num [oddBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Inspect a closing-bond matrix entry directly on an odd-length three-spin ring. -/
lemma three_site_closing_bond_independent :
    spinHamiltonian 2 1 1 (fun _ => 0)
      (fun j : Fin 3 => if j = 1 then 0 else 1) = -1 := by
  let y : Basis 3 := fun _ => 0
  let x : Basis 3 := fun j => if j = 1 then 0 else 1
  change spinHamiltonian 2 1 1 y x = -1
  have hxy : y ≠ x := by decide
  have h01 : (spinX (0 : Fin 3) * spinX (1 : Fin 3) : Operator 3) y x = 0 := by
    rw [spinXX_apply]
    have hne : y ≠ x + (siteMask (0 : Fin 3) + siteMask 1) := by decide
    simp only [hne, ↓reduceIte]
  have h12 : (spinX (1 : Fin 3) * spinX (2 : Fin 3) : Operator 3) y x = 0 := by
    rw [spinXX_apply]
    have hne : y ≠ x + (siteMask (1 : Fin 3) + siteMask 2) := by decide
    simp only [hne, ↓reduceIte]
  have h20 : (spinX (2 : Fin 3) * spinX (0 : Fin 3) : Operator 3) y x = 1 := by
    rw [spinXX_apply]
    have he : y = x + (siteMask (2 : Fin 3) + siteMask 0) := by decide
    simp only [he, ↓reduceIte]
  have hZ (j : Fin 3) : spinZ j y x = 0 := by
    rw [spinZ_apply]
    simp only [hxy, ↓reduceIte]
  norm_num [spinHamiltonian, openSpinHamiltonian, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Fin.sum_univ_two, Fin.sum_univ_three, h01, h12, h20, hZ, smul_eq_mul]

/-- At zero coupling and field the original spin matrix vanishes before any diagonalization. -/
lemma zero_spin_hamiltonian_independent (n : ℕ) :
    spinHamiltonian n 0 0 = 0 := by
  simp [spinHamiltonian, openSpinHamiltonian]

end PhyslibExtTest.CondensedMatter.QuantumIsingCritical

#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCritical.two_site_ground_independent
#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCritical.two_site_periodic_independent
#print axioms
  PhyslibExtTest.CondensedMatter.QuantumIsingCritical.three_site_closing_bond_independent
#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCritical.zero_spin_hamiltonian_independent
