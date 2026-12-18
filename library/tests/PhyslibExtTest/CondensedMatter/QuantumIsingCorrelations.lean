/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingCorrelations
import PhyslibExt.CondensedMatter.QuantumIsingSpectrum

/-! Independent original-site Z checks at two and three spins.
The explicit vectors are checked directly; these tests do not identify their
projectors with the constructed general-chain vacuum density. -/

open scoped BigOperators ComplexOrder
open PhyslibExt.CondensedMatter
open QuantumIsingJordanWigner QuantumIsingSpectrum QuantumIsingCorrelations
  QuantumIsingMagnetization

namespace PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations

private noncomputable def mean {s : ℕ} (v : Fin s → ℂ) (A : Matrix (Fin s) (Fin s) ℂ) : ℝ :=
  ((star v) ⬝ᵥ (A.mulVec v)).re / ((star v) ⬝ᵥ v).re

private noncomputable def v2 : Fin 2 → ℂ := ![(1 : ℂ) + (Real.sqrt 2 : ℂ), 1]
private def z2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Actual site-Z restrictions to the even parity block have mean 1/√2 and covariance 1/2. -/
lemma two_site_covariance :
    let A := (Matrix.reindex parityBasis.symm parityBasis.symm
      (spinZ (0 : Fin 2))).submatrix Sum.inl Sum.inl
    let B := (Matrix.reindex parityBasis.symm parityBasis.symm
      (spinZ (1 : Fin 2))).submatrix Sum.inl Sum.inl
    mean v2 A = 1 / Real.sqrt 2 ∧
      mean v2 (A * B) - mean v2 A * mean v2 B = 1 / 2 := by
  classical
  dsimp only
  have val1 : (1 : ZMod 2).val = 1 := by decide
  have ha : (Matrix.reindex parityBasis.symm parityBasis.symm
      (spinZ (0 : Fin 2))).submatrix Sum.inl Sum.inl = z2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.submatrix_apply, Matrix.reindex_apply, parityBasis,
        parityState, spinZ_apply, z2, Matrix.diagonal, funext_iff,
        Fin.forall_fin_two, val1]
  have hb : (Matrix.reindex parityBasis.symm parityBasis.symm
      (spinZ (1 : Fin 2))).submatrix Sum.inl Sum.inl = z2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.submatrix_apply, Matrix.reindex_apply, parityBasis,
        parityState, spinZ_apply, z2, Matrix.diagonal, funext_iff,
        Fin.forall_fin_two, val1]
  rw [ha, hb]
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hn : ((star v2) ⬝ᵥ v2).re = 4 + 2 * Real.sqrt 2 := by
    norm_num [v2, dotProduct, Fin.sum_univ_two, Complex.star_def]
    nlinarith
  have hm : ((star v2) ⬝ᵥ (z2.mulVec v2)).re = 2 + 2 * Real.sqrt 2 := by
    norm_num [v2, z2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.star_def, Matrix.diagonal]
    nlinarith
  have hmean : mean v2 z2 = 1 / Real.sqrt 2 := by
    unfold mean
    rw [hn, hm]
    field_simp
    nlinarith
  constructor
  · exact hmean
  · have hz : z2 * z2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [z2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
    rw [hz, hmean]
    have hd : 4 + 2 * Real.sqrt 2 ≠ 0 := by positivity
    have hv : mean v2 1 = 1 := by
      unfold mean
      rw [Matrix.one_mulVec, hn]
      exact div_self hd
    rw [hv]
    field_simp
    nlinarith

private def threeState : Fin 8 → Basis 3 :=
  ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
    ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]
private noncomputable def threeBasis : Fin 8 ≃ Basis 3 :=
  Equiv.ofBijective threeState (by decide)
private def v3 : Fin 8 → ℂ := ![3, 0, 0, 1, 0, 1, 1, 0]
private def z30 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]
private def z31 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1]

/-- Both raw diagonal matrices are the actual original-site Pauli Z operators. -/
lemma three_site_actual_z :
    Matrix.reindex threeBasis.symm threeBasis.symm (spinZ (0 : Fin 3)) = z30 ∧
    Matrix.reindex threeBasis.symm threeBasis.symm (spinZ (1 : Fin 3)) = z31 := by
  classical
  have v1 : (1 : ZMod 2).val = 1 := by decide
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, threeBasis, threeState, spinZ_apply,
      z30, z31, Matrix.diagonal, funext_iff, Fin.forall_fin_succ, v1]

/-- The original-site means are both 2/3; their connected covariance is 2/9. -/
lemma three_site_covariance :
    let A := Matrix.reindex threeBasis.symm threeBasis.symm (spinZ (0 : Fin 3))
    let B := Matrix.reindex threeBasis.symm threeBasis.symm (spinZ (1 : Fin 3))
    mean v3 A = 2 / 3 ∧ mean v3 B = 2 / 3 ∧
      mean v3 (A * B) - mean v3 A * mean v3 B = 2 / 9 := by
  dsimp only
  rw [three_site_actual_z.1, three_site_actual_z.2]
  norm_num [mean, v3, z30, z31, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Complex.star_def, Matrix.diagonal_mul_diagonal]


/-- The mixed coefficient contraction is the actual Hermitian Jordan–Wigner
Majorana XY trace, with the phase forced by B = -i Y. -/
theorem actual_majoranaXY_trace {N : ℕ} [NeZero N] (J : ℝ) (hJ : 0 < J)
    (i j : ZMod N) :
    Matrix.trace (majoranaX ((ZMod.finEquiv N).symm i) *
      majoranaY ((ZMod.finEquiv N).symm j) * vacuum J J false) =
        Complex.I * contraction (aCoefficients J i) (bCoefficients J j) := by
  have h := modeField_pair_trace J J false (aCoefficients J i) (bCoefficients J j)
  rw [a_modes J hJ.le i, b_modes J hJ.le j,
    (site_majorana_fields i).1, (site_majorana_fields j).2] at h
  have ht : (-Complex.I) * Matrix.trace
      (majoranaX ((ZMod.finEquiv N).symm i) *
        majoranaY ((ZMod.finEquiv N).symm j) * vacuum J J false) =
      contraction (aCoefficients J i) (bCoefficients J j) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using h
  have hunit : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, ← pow_two, Complex.I_sq]
    norm_num
  calc
    _ = 1 * Matrix.trace (majoranaX ((ZMod.finEquiv N).symm i) *
        majoranaY ((ZMod.finEquiv N).symm j) * vacuum J J false) := by simp
    _ = (Complex.I * (-Complex.I)) * Matrix.trace
        (majoranaX ((ZMod.finEquiv N).symm i) *
          majoranaY ((ZMod.finEquiv N).symm j) * vacuum J J false) := by rw [hunit]
    _ = Complex.I * ((-Complex.I) * Matrix.trace
        (majoranaX ((ZMod.finEquiv N).symm i) *
          majoranaY ((ZMod.finEquiv N).symm j) * vacuum J J false)) := mul_assoc _ _ _
    _ = _ := by rw [ht]

/-- The constructed three-spin critical vacuum, not an independent test vector,
has the adjacent original-site covariance 2/9 at the nonzero coupling J = 1. -/
theorem three_spin_constructed_vacuum_covariance :
    criticalConnectedCovariance 1 3 1 = 2 / 9 := by
  unfold criticalConnectedCovariance
  rw [critical_connected_covariance (N := 3) 1 (by norm_num) 1 (by norm_num) (by norm_num)]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have ha : (2 * (1 : ℝ) - 1) * Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
  have hb : (2 * (1 : ℝ) + 1) * Real.pi / (2 * (3 : ℝ)) = Real.pi / 2 := by ring
  rw [ha, hb, Real.sin_pi_div_six, Real.sin_pi_div_two]
  norm_num

/-- The public finite covariance theorem applies at every positive distinct
cyclic distance and yields a strict positivity statement for the actual vacuum. -/
theorem distinct_constructed_vacuum_covariance_pos {N : ℕ} [NeZero N]
    (J : ℝ) (hJ : 0 < J) (r : ℕ) (hr : 0 < r) (hrN : r < N) :
    0 < criticalConnectedCovariance J N r := by
  unfold criticalConnectedCovariance
  rw [critical_connected_covariance J hJ r hr hrN]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_iff.mpr hr
  have hrN1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hrN
  have hd : 0 < 2 * (N : ℝ) := by positivity
  have hm0 : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hp0 : 0 < 2 * (r : ℝ) + 1 := by linarith
  have hmN : 2 * (r : ℝ) - 1 < 2 * (N : ℝ) := by linarith
  have hpN : 2 * (r : ℝ) + 1 < 2 * (N : ℝ) := by linarith
  have hm : 0 < Real.sin ((2 * (r : ℝ) - 1) * Real.pi / (2 * N)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos hm0 Real.pi_pos) hd
    · apply (div_lt_iff₀ hd).2
      nlinarith [mul_lt_mul_of_pos_right hmN Real.pi_pos]
  have hp : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * N)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos hp0 Real.pi_pos) hd
    · apply (div_lt_iff₀ hd).2
      nlinarith [mul_lt_mul_of_pos_right hpN Real.pi_pos]
  exact div_pos (by norm_num) (mul_pos (mul_pos (pow_pos hN 2) hm) hp)


end PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations

#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations.two_site_covariance
#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations.three_site_actual_z
#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations.three_site_covariance

#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations.actual_majoranaXY_trace
#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations.three_spin_constructed_vacuum_covariance
#print axioms PhyslibExtTest.CondensedMatter.QuantumIsingCorrelations.distinct_constructed_vacuum_covariance_pos
