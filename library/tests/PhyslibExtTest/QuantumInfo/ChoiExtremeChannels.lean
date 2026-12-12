/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ChoiExtremeChannels
import Mathlib.LinearAlgebra.Matrix.Notation

namespace PhyslibExtTest.QuantumInfo.ChoiExtremeChannels

open Matrix PhyslibExt.QuantumInfo.Channels
open scoped Matrix

-- Erasure to the first basis state is extreme despite having two Kraus operators. Their four
-- ordered products are the four matrix units, not merely four distinct matrices.
private abbrev Q := Fin 2
private def reset (i : Q) : Matrix Q Q ℂ := single 0 i 1
private def dephase (i : Q) : Matrix Q Q ℂ := single i i 1

private lemma reset_prod (i j : Q) : (reset i)ᴴ * reset j = single i j 1 := by
  ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [reset, Matrix.mul_apply, conjTranspose_apply, single_apply, Fin.sum_univ_two]

private lemma reset_complete : ∑ i, (reset i)ᴴ * reset i = 1 := by
  simp only [reset_prod, Fin.sum_univ_two]; ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [single_apply, Matrix.one_apply]

example : (ofKraus reset reset_complete).map ∈
    (Set.range (fun Ψ : CPTPMap Q Q ↦ Ψ.map)).extremePoints ℝ := by
  have li : LinearIndependent ℂ reset := by
    apply Fintype.linearIndependent_iff.mpr; intro c h i
    have e := congrFun (congrFun h 0) i
    fin_cases i <;> simpa [reset, Fin.sum_univ_two, Matrix.smul_apply, single_apply] using e
  apply (extreme_iff_linearIndependent_krausProducts _ reset (ofKraus_map ..) li).mpr
  apply Fintype.linearIndependent_iff.mpr; intro c h ij
  obtain ⟨i, j⟩ := ij
  have e := congrFun (congrFun h i) j
  fin_cases i <;> fin_cases j <;>
    simpa [reset_prod, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, single_apply,
      smul_eq_mul, mul_ite, ← ite_and] using e

-- Dephasing also has two independent Kraus operators, but the product indexed by (0,1) is zero.
private lemma dephase_prod (i j : Q) :
    (dephase i)ᴴ * dephase j = if i = j then single i i 1 else 0 := by
  ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [dephase, Matrix.mul_apply, conjTranspose_apply, single_apply, Fin.sum_univ_two]

private lemma dephase_complete : ∑ i, (dephase i)ᴴ * dephase i = 1 := by
  simp only [dephase_prod, ite_true, Fin.sum_univ_two]; ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [single_apply, Matrix.one_apply]

example : (ofKraus dephase dephase_complete).map ∉
    (Set.range (fun Ψ : CPTPMap Q Q ↦ Ψ.map)).extremePoints ℝ := by
  have li : LinearIndependent ℂ dephase := by
    apply Fintype.linearIndependent_iff.mpr; intro c h i
    have e := congrFun (congrFun h i) i
    fin_cases i <;> simpa [dephase, Fin.sum_univ_two, Matrix.smul_apply, single_apply] using e
  intro h
  have all := (extreme_iff_linearIndependent_krausProducts _ dephase (ofKraus_map ..) li).mp h
  exact all.ne_zero (0, 1) (by simp [dephase_prod])

end PhyslibExtTest.QuantumInfo.ChoiExtremeChannels
