/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryFano

/-!
# Tests for the binary Fano inequality
-/

@[expose] public section

open _root_.InformationTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.InformationTheory.BinaryFano

#print axioms InformationTheory.binary_fano_inequality

/-- Build a joint `PMF (Fin 2 × Fin 2)` from its four nonnegative rational masses summing to `1`. -/
private noncomputable def mkJoint (a00 a01 a10 a11 : ℝ≥0)
    (hsum : a00 + a01 + a10 + a11 = 1) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun x : Fin 2 × Fin 2 ↦
    ((if x.1 = 0 then (if x.2 = 0 then a00 else a01)
      else (if x.2 = 0 then a10 else a11) : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
    norm_cast
    simpa [add_assoc] using hsum)

private theorem fst_toReal_half {a00 a01 a10 a11 : ℝ≥0} (hsum : a00 + a01 + a10 + a11 = 1)
    (h0 : (a00 : ℝ) + a01 = 1 / 2) (h1 : (a10 : ℝ) + a11 = 1 / 2) (a : Fin 2) :
    (((mkJoint a00 a01 a10 a11 hsum).map Prod.fst) a).toReal = 1 / 2 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
    fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  rw [Fintype.sum_prod_type]
  fin_cases a <;> simp [mkJoint, Fin.sum_univ_two, h0, h1]

/-- Boundary case `p = 1` (noiseless identity channel with zero off-diagonal masses). -/
example :
    1 - Real.binEntropy (1 : Set.Icc (0 : ℝ) 1) / Real.log 2 ≤
      finiteMutualInformation (mkJoint (1 / 2) 0 0 (1 / 2) (by norm_num)) := by
  apply binary_fano_inequality _ (fst_toReal_half _ (by norm_num) (by norm_num)) ⟨1, by norm_num⟩
  simp [mkJoint]; norm_num

/-- Boundary case `p = 0` (noiseless bit-flip channel with zero diagonal masses). -/
example :
    1 - Real.binEntropy (0 : Set.Icc (0 : ℝ) 1) / Real.log 2 ≤
      finiteMutualInformation (mkJoint 0 (1 / 2) (1 / 2) 0 (by norm_num)) := by
  apply binary_fano_inequality _ (fst_toReal_half _ (by norm_num) (by norm_num)) ⟨0, by norm_num⟩
  simp [mkJoint]

/-- Independent uniform channel (`p = 1/2`), where `I(X; Y) = 0 = 1 - h₂(1/2)`. -/
example :
    1 - Real.binEntropy (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) / Real.log 2 ≤
      finiteMutualInformation (mkJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)) := by
  apply binary_fano_inequality _ (fst_toReal_half _ (by norm_num) (by norm_num))
    ⟨1 / 2, by norm_num⟩
  simp [mkJoint]; norm_num

/-- Deterministic `Y = 0` channel (`p = 1/2`, zero mass on `Y = 1`). -/
example :
    1 - Real.binEntropy (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) / Real.log 2 ≤
      finiteMutualInformation (mkJoint (1 / 2) 0 (1 / 2) 0 (by norm_num)) := by
  apply binary_fano_inequality _ (fst_toReal_half _ (by norm_num) (by norm_num))
    ⟨1 / 2, by norm_num⟩
  simp [mkJoint]

/-- Asymmetric Z-like channel (`p = 3/4`, one zero atom `q (0, 1) = 0`). -/
example :
    1 - Real.binEntropy (⟨3 / 4, by norm_num⟩ : Set.Icc (0 : ℝ) 1) / Real.log 2 ≤
      finiteMutualInformation (mkJoint (1 / 2) 0 (1 / 4) (1 / 4) (by norm_num)) := by
  apply binary_fano_inequality _ (fst_toReal_half _ (by norm_num) (by norm_num))
    ⟨3 / 4, by norm_num⟩
  simp [mkJoint]; norm_num

end MathlibExtTest.InformationTheory.BinaryFano
