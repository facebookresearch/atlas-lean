/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.BuresWassersteinUnitary
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace BuresWassersteinUnitaryTest

-- At zero the polar part can be singular: the squared distance from zero to B is tr B.
example {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hb : B.PosSemidef) :
    IsLeast {v : ℝ | ∃ U : unitaryGroup (Fin n) ℂ, ‖CFC.sqrt B * U.val‖ ^ 2 = v} B.trace.re := by
  simpa using (PosSemidef.bures_wasserstein_unitary_minimum (A := 0) PosSemidef.zero hb).1

private abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def P : Two := !![1, 0; 0, 0]
private noncomputable def Q : Two := !![9/25, -(12/25) * Complex.I; (12/25) * Complex.I, 16/25]

-- Two singular, noncommuting rank-one projections. Ignoring the alignment gives 32/25;
-- optimizing gives 4/5 and strictly improves it.
example : P * Q ≠ Q * P ∧
    IsLeast {v : ℝ | ∃ U : unitaryGroup (Fin 2) ℂ, ‖P - Q * U.val‖ ^ 2 = v} (4/5) ∧
    ‖P - Q‖ ^ 2 = 32/25 := by
  have pstar : Pᴴ = P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have qstar : Qᴴ = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, conjTranspose_apply, Complex.ext_iff]
  have pp : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have qq : Q * Q = Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
  have hp : P.PosSemidef := by simpa only [pstar, pp] using posSemidef_self_mul_conjTranspose P
  have hq : Q.PosSemidef := by simpa only [qstar, qq] using posSemidef_self_mul_conjTranspose Q
  let H := (3/5 : ℝ) • P
  have hH : 0 ≤ H := smul_nonneg (by norm_num) hp.nonneg
  have hh : H * H = P * Q * P := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H, P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Complex.real_smul, Complex.ext_iff]
  have h := (hp.bures_wasserstein_unitary_minimum hq).1
  rw [CFC.sqrt_unique pp hp.nonneg, CFC.sqrt_unique qq hq.nonneg, CFC.sqrt_unique hh hH] at h
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have e := congrArg (fun M : Two ↦ (M 0 1).im) he
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at e
  · convert h using 1
    norm_num [H, trace_smul, Matrix.trace, Matrix.diag, P, Q, Fin.sum_univ_two, Complex.real_smul]
  · rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Complex.sq_norm]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Complex.normSq_nonneg ((P - Q) i j))]
    norm_num [Fin.sum_univ_two, Matrix.sub_apply, P, Q, Complex.normSq_apply]

end BuresWassersteinUnitaryTest
