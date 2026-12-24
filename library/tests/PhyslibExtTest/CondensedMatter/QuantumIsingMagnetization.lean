/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingMagnetization
import PhyslibExt.CondensedMatter.QuantumIsingSpectrum

/-!
# Independent quantum Ising transverse magnetization checks

## i. Overview

Explicit two-site and three-site vectors check the original spin Hamiltonian
and total Pauli Z observable independently of the Bogoliubov construction.
A zero-coupling example checks the positive-coupling boundary.

## ii. Key results

The two-site normalized mean is 1/√2 and the three-site mean is 2/3.

## iii. Table of contents

Two-site parity matrices, the original three-site matrices and the zero-coupling case.
-/

open scoped BigOperators ComplexOrder
open PhyslibExt.CondensedMatter
open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov
  QuantumIsingOccupations QuantumIsingPhysicalParity QuantumIsingVacuumParity
  QuantumIsingPhysicalSelection QuantumIsingCritical

namespace PhyslibExtTest.CondensedMatter.QuantumIsingMagnetization

open PhyslibExt.CondensedMatter.QuantumIsingSpectrum
open PhyslibExt.CondensedMatter.QuantumIsingMagnetization

/-- An explicit even-block two-site vector (1 + √2, 1), independent of the occupation
  construction. -/
noncomputable def twoSiteVector : Fin 2 → ℂ := ![(1 : ℂ) + (Real.sqrt 2 : ℂ), 1]

/-- The original total Z matrix in the actual two-site parity basis. -/
lemma two_site_raw_transverse_blocks :
    Matrix.reindex parityBasis.symm parityBasis.symm (∑ j : Fin 2, spinZ j) =
      Matrix.fromBlocks (!![(2 : ℂ), 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ)
        0 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  classical
  have v1 : (1 : ZMod 2).val = 1 := by decide
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, parityBasis, parityState, Matrix.sum_apply,
      Fin.sum_univ_two, spinZ_apply, Matrix.fromBlocks, funext_iff,
      Fin.forall_fin_two, v1]

/-- An independently constructed actual even-block ground vector and its normalized Z mean. -/
lemma two_site_ground_vector_and_mean :
    (evenBlock 1 1).mulVec twoSiteVector =
      (-2 * (Real.sqrt 2 : ℂ)) • twoSiteVector ∧
    ((star twoSiteVector) ⬝ᵥ
      ((!![(2 : ℂ), 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ).mulVec twoSiteVector)).re /
      (2 * ((star twoSiteVector) ⬝ᵥ twoSiteVector).re) = 1 / Real.sqrt 2 := by
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hr
  constructor
  · ext i
    fin_cases i <;>
      norm_num [evenBlock, twoSiteVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination 2 * hc
    · ring
  · have hn : ((star twoSiteVector) ⬝ᵥ twoSiteVector).re = 4 + 2 * Real.sqrt 2 := by
      norm_num [twoSiteVector, dotProduct, Fin.sum_univ_two, Complex.star_def]
      nlinarith
    have hm : ((star twoSiteVector) ⬝ᵥ
        ((!![(2 : ℂ), 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ).mulVec twoSiteVector)).re =
        4 + 4 * Real.sqrt 2 := by
      norm_num [twoSiteVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Complex.star_def]
      nlinarith
    rw [hn, hm]
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hd : 2 * (4 + 2 * Real.sqrt 2) ≠ 0 := by positivity
    field_simp [hd, hs.ne']
    nlinarith

/-- Binary ordering 000,001,010,011,100,101,110,111 of the original three-spin basis. -/
def threeState : Fin 8 → Basis 3 :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
    ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

/-- The explicit binary equivalence from eight indices to the original three-spin basis. -/
noncomputable def threeBasis : Fin 8 ≃ Basis 3 :=
  Equiv.ofBijective threeState (by decide)

/-- The independently expanded three-site matrix at J = h = 1, including all three periodic
  bonds. -/
def rawThreeHamiltonian : Matrix (Fin 8) (Fin 8) ℂ :=
  !![-3, 0, 0, -1, 0, -1, -1, 0;
      0, -1, -1, 0, -1, 0, 0, -1;
      0, -1, -1, 0, -1, 0, 0, -1;
     -1, 0, 0, 1, 0, -1, -1, 0;
      0, -1, -1, 0, -1, 0, 0, -1;
     -1, 0, 0, -1, 0, 1, -1, 0;
     -1, 0, 0, -1, 0, -1, 1, 0;
      0, -1, -1, 0, -1, 0, 0, 3]

/-- The direct diagonal matrix of the three-site total Pauli Z observable. -/
def rawThreeZ : Matrix (Fin 8) (Fin 8) ℂ := Matrix.diagonal ![3, 1, 1, -1, 1, -1, -1, -3]

/-- The rational three-site vector (3, 0, 0, 1, 0, 1, 1, 0), independent of Bogoliubov mixing. -/
def threeSiteVector : Fin 8 → ℂ := ![3, 0, 0, 1, 0, 1, 1, 0]

set_option maxHeartbeats 2000000 in
-- Expanding all 64 entries of the original three-qubit matrix requires additional heartbeats.
private lemma raw_three_hamiltonian :
    Matrix.reindex threeBasis.symm threeBasis.symm (spinHamiltonian 2 1 1) =
      rawThreeHamiltonian := by
  classical
  have v1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, threeBasis, threeState, spinHamiltonian,
      openSpinHamiltonian, Fin.sum_univ_two, Fin.sum_univ_three, spinXX_apply,
      spinZ_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, rawThreeHamiltonian,
      QuantumIsingJordanWigner.siteMask, Fin.sum_univ_succ,
      funext_iff, Fin.forall_fin_succ, v1, h2] <;>
    norm_num [Matrix.vecHead, Matrix.vecTail, QuantumIsingJordanWigner.siteMask, v1, h2]

private lemma raw_three_transverse :
    Matrix.reindex threeBasis.symm threeBasis.symm (∑ j : Fin 3, spinZ j) = rawThreeZ := by
  classical
  have v1 : (1 : ZMod 2).val = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, threeBasis, threeState, Matrix.sum_apply,
      Fin.sum_univ_three, spinZ_apply, rawThreeZ, Matrix.diagonal,
      funext_iff, Fin.forall_fin_succ, v1]

/-- The actual odd-length spin matrix, including closing bond, has a rational ground
vector (3,0,0,1,0,1,1,0) with normalized total-Z mean 2/3. -/
lemma three_site_raw_ground_vector_and_mean :
    (Matrix.reindex threeBasis.symm threeBasis.symm (spinHamiltonian 2 1 1)).mulVec
      threeSiteVector = (-4 : ℂ) • threeSiteVector ∧
    ((star threeSiteVector) ⬝ᵥ
      ((Matrix.reindex threeBasis.symm threeBasis.symm (∑ j : Fin 3, spinZ j)).mulVec
        threeSiteVector)).re /
      (3 * ((star threeSiteVector) ⬝ᵥ threeSiteVector).re) = 2 / 3 := by
  rw [raw_three_hamiltonian, raw_three_transverse]
  constructor
  · ext i
    fin_cases i <;>
      norm_num [rawThreeHamiltonian, threeSiteVector, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]
  · norm_num [rawThreeZ, threeSiteVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Complex.star_def]

/-- At J=h=0 the actual canonical-vacuum mean is 1, so the positive-coupling
critical magnetization formula cannot be applied to that chosen vacuum. -/
lemma zero_coupling_vacuum_counterexample :
    spinHamiltonian 1 0 0 = 0 ∧
    (Matrix.trace (transverseSpin * vacuum (N := 2) 0 0 false)).re / 2 = 1 ∧
    (1 : ℝ) ≠ 1 / (2 * Real.sin (halfAngle 2)) := by
  constructor
  · simp [spinHamiltonian, openSpinHamiltonian]
  constructor
  · rw [vacuum_transverseSpin_trace]
    norm_num [mixingCos, mixingSin, bandVector]
  · have ha : halfAngle 2 = Real.pi / 4 := by unfold halfAngle; norm_num
    rw [ha, Real.sin_pi_div_four]
    have hs : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    intro h
    have he := (eq_div_iff (by positivity : 2 * (Real.sqrt 2 / 2) ≠ 0)).mp h
    nlinarith

end PhyslibExtTest.CondensedMatter.QuantumIsingMagnetization

#print axioms
  PhyslibExtTest.CondensedMatter.QuantumIsingMagnetization.two_site_raw_transverse_blocks
#print axioms
  PhyslibExtTest.CondensedMatter.QuantumIsingMagnetization.two_site_ground_vector_and_mean
#print axioms
  PhyslibExtTest.CondensedMatter.QuantumIsingMagnetization.three_site_raw_ground_vector_and_mean
#print axioms
  PhyslibExtTest.CondensedMatter.QuantumIsingMagnetization.zero_coupling_vacuum_counterexample
