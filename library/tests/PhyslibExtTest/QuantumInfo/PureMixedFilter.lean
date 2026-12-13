/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PureMixedFilter

noncomputable section
open Matrix HermitianMat PhyslibExt.QuantumInfo.PureMixedFilter
open scoped InnerProductSpace
namespace PhyslibExtTest.QuantumInfo.PureMixedFilter

/-- A pure input with a nonzero component outside the mixed state's support. -/
private def signal : Ket (Fin 3) := ⟨![⟨3 / 5, 0⟩, 0, ⟨0, 4 / 5⟩], by
  norm_num [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]⟩
/-- Equal mixture of the first two basis states. -/
private def mixed : MState (Fin 3) := MState.ofClassical (ProbDistribution.mk' ![1 / 2, 1 / 2, 0]
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three]))
private lemma expect (v : Fin 3 → ℝ) : inner ℝ (HermitianMat.diagonal ℂ v) (MState.pure signal).M=
    9 / 25 * v 0 + 16 / 25 * v 2 := by
  rw [inner_eq_re_trace]
  change (∑ i, (Matrix.diagonal (fun i ↦ (v i : ℂ)) *
    vecMulVec signal.vec (star signal.vec)) i i).re = _
  simp_rw [Matrix.diagonal_mul, Matrix.vecMulVec_apply]
  simp [Fin.sum_univ_three, signal, RCLike.star_def, Complex.mul_re, Complex.mul_im]
  ring
private lemma values : inner ℝ mixed.M.supportProj (MState.pure signal).M = 9 / 25 ∧
    inner ℝ (MState.pure signal).M mixed.M = 9 / 50 := by
  have m : mixed.M = HermitianMat.diagonal ℂ ![1 / 2, 1 / 2, 0] := rfl
  constructor
  · rw [supportProj_eq_cfc, m, HermitianMat.cfc_diagonal, expect]; norm_num [Function.comp_def]
  · rw [real_inner_comm mixed.M (MState.pure signal).M, m, expect]; norm_num

-- Small pure prior: the mixed state is never mistaken for the pure input, but the pure
-- input is always inconclusive. The upper endpoint q=1 is optimal.
example : IsLeast (filterFailures signal mixed (1 / 10)) (131 / 500) := by
  have h := least_failure signal mixed (1 / 10) (by norm_num) (by norm_num)
  rw [values.1, values.2] at h
  have r : 1 ≤ Real.sqrt ((1 - 1 / 10) * (9 / 50) / (1 / 10)) := Real.le_sqrt_of_sq_le (by norm_num)
  convert h using 1; rw [filterValue, ite_eq_right (by norm_num), min_eq_left r]; norm_num

-- Large pure prior selects the other projective endpoint q=r = 9/25, not q=1.
example : IsLeast (filterFailures signal mixed (9 / 10)) (187 / 500) := by
  have h := least_failure signal mixed (9 / 10) (by norm_num) (by norm_num)
  rw [values.1, values.2] at h
  have r : Real.sqrt ((1 - 9 / 10) * (9 / 50) / (9 / 10)) ≤ 9 / 25 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  convert h using 1; rw [filterValue, ite_eq_right (by norm_num),
    max_eq_left ((min_le_right _ _).trans r)]; norm_num

-- At equal priors a pure alternative gives the Ivanovic–Dieks–Peres interior value:
-- the failure probability is the magnitude of their overlap, 3/5, not its square.
private def other : Ket (Fin 3) := ⟨![1, 0, 0], by norm_num [Fin.sum_univ_three]⟩
example : IsLeast (filterFailures signal (MState.pure other) (1 / 2)) (3 / 5) := by
  have d : (MState.pure other).M = HermitianMat.diagonal ℂ ![1, 0, 0] := by
    apply HermitianMat.ext; ext i j
    change other.vec i * star (other.vec j) = Matrix.diagonal (fun k ↦ ((![1, 0, 0] k : ℝ) : ℂ)) i j
    fin_cases i <;> fin_cases j <;> norm_num [other, Matrix.diagonal_apply]
  have h := least_failure signal (MState.pure other) (1 / 2) (by norm_num) (by norm_num)
  have r : inner ℝ (MState.pure other).M.supportProj (MState.pure signal).M = 9 / 25 := by
    rw [supportProj_eq_cfc, d, HermitianMat.cfc_diagonal, expect]; norm_num [Function.comp_def]
  have s : inner ℝ (MState.pure signal).M (MState.pure other).M = 9 / 25 := by
    rw [real_inner_comm (MState.pure other).M (MState.pure signal).M, d, expect]; norm_num
  rw [r, s] at h; have root : Real.sqrt ((1 - 1 / 2) * (9 / 25) / (1 / 2)) = 3 / 5 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  convert h using 1; rw [filterValue, ite_eq_right (by norm_num), root]; norm_num

-- If the support is perpendicular to the signal, the support measurement never fails.
example (η : ℝ) (hη : 0 < η) (hu : η < 1) :
    IsLeast (filterFailures signal (MState.ofClassical (ProbDistribution.constant (1 : Fin 3)))
      η) 0 := by
  let ρ := MState.ofClassical (ProbDistribution.constant (1 : Fin 3))
  have d : ρ.M = HermitianMat.diagonal ℂ
      (fun i ↦ ((ProbDistribution.constant (1 : Fin 3) i) : ℝ)) :=
    rfl
  have r : inner ℝ ρ.M.supportProj (MState.pure signal).M = 0 := by
    rw [supportProj_eq_cfc, d, HermitianMat.cfc_diagonal, expect]
    norm_num [Function.comp_def, ProbDistribution.constant_eq]
  have h := least_failure signal ρ η hη hu; simpa only [r, filterValue, ite_true] using h

-- A full-rank mixed alternative forces q=1. It can still be identified conclusively.
example : IsLeast (filterFailures signal (MState.uniform : MState (Fin 3)) (1 / 2)) (2 / 3) := by
  let ρ : MState (Fin 3) := MState.uniform
  have d : ρ.M = HermitianMat.diagonal ℂ (fun _ ↦ 1 / 3) := by
    change HermitianMat.diagonal ℂ (fun i : Fin 3 ↦ ((ProbDistribution.uniform i) : ℝ)) = _
    rfl
  have r : inner ℝ ρ.M.supportProj (MState.pure signal).M = 1 := by
    rw [supportProj_eq_cfc, d, HermitianMat.cfc_diagonal, expect]; norm_num [Function.comp_def]
  have s : inner ℝ (MState.pure signal).M ρ.M = 1 / 3 := by
    rw [real_inner_comm ρ.M (MState.pure signal).M, d, expect]; norm_num
  have h := least_failure signal ρ (1 / 2) (by norm_num) (by norm_num)
  rw [r, s] at h; convert h using 1; rw [filterValue, ite_eq_right (by norm_num),
    max_eq_left (min_le_left _ _)]; norm_num

end PhyslibExtTest.QuantumInfo.PureMixedFilter
