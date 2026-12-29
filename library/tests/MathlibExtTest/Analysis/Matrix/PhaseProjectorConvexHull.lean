/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.PhaseProjectorConvexHull
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A singular completion and the sharp off-diagonal bound

The matrix $E_{01}/2$ has a singular trace-one completion in dimension three. Doubling its
only nonzero entry is impossible for *any* trace-one completion. An imaginary phase on a
coordinate projection also gives a non-Hermitian atom directly.
-/

open scoped ComplexOrder
namespace Matrix.PhaseProjector.Examples
private abbrev F := Fin 3
private abbrev M := Matrix F F ℂ
private def E : M := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
private def P : M := diagonal ![1, 1, 0]
private def L : M := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
private def R : M := !![0, 1, 0; 0, 0, 0; 1, 0, 0]
private def atomSet : Set M := {D | ∃ (ζ : ℂ) (v : F → ℂ), ‖ζ‖ = 1 ∧
  (∑ i, Complex.normSq (v i)) = 1 ∧ ζ • vecMulVec v (star v) = D}
private noncomputable def X : M := (1 / 2 : ℝ) • P
private noncomputable def Y : M := (1 / 2 : ℝ) • E
private lemma completion : X.PosSemidef ∧ X.trace = 1 ∧ (fromBlocks X Y Yᴴ X).PosSemidef := by
  have gram : Lᴴ * L = P ∧ Rᴴ * R = P ∧ Lᴴ * R = E := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> rw [Matrix.mul_apply] <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ, conjTranspose_apply, L, R, P, E, diagonal]
  have hP := gram.1 ▸ posSemidef_conjTranspose_mul_self L
  have reverse : Rᴴ * L = Eᴴ := by simpa using congrArg Matrix.conjTranspose gram.2.2
  have full := posSemidef_conjTranspose_mul_self (fromCols L R)
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    gram.1, gram.2.1, gram.2.2, reverse] at full
  refine ⟨hP.smul (by norm_num : 0 ≤ (1 / 2 : ℝ)), ?_, ?_⟩
  · norm_num [X, P, trace_smul, trace_diagonal, Fin.sum_univ_succ, Complex.real_smul]
  · simpa [X, Y, conjTranspose_smul, fromBlocks_smul] using full.smul (by norm_num : 0 ≤ (1/2 : ℝ))
example : X.det = 0 ∧ Yᴴ ≠ Y ∧ Y ∈ convexHull ℝ atomSet := by
  refine ⟨by norm_num [X, P, det_fin_three, diagonal], ?_,
    (mem_convexHull_iff_block_completion Y).2 ⟨X, completion⟩⟩
  intro h; have e := congrArg (fun D : M ↦ D 0 1) h
  norm_num [Y, E, conjTranspose_apply, Complex.real_smul] at e

-- Test the forward direction with a nonreal phase.
example : ∃ B : M, B.PosSemidef ∧ B.trace = 1 ∧
    (fromBlocks B (Complex.I • diagonal ![1, 0, 0] : M)
      (Complex.I • diagonal ![1, 0, 0] : M)ᴴ B).PosSemidef := by
  apply (mem_convexHull_iff_block_completion _).1; apply subset_convexHull ℝ _
  refine ⟨Complex.I, ![1, 0, 0], Complex.norm_I, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, vecMulVec, diagonal]

private lemma not_mem : E ∉ convexHull ℝ atomSet := by
  intro h; obtain ⟨B, hB, tr, hb⟩ := (mem_convexHull_iff_block_completion E).1 h
  let u : F → ℂ := ![1, 0, 0]
  let v : F → ℂ := ![0, -1, 0]
  have q := hb.re_dotProduct_nonneg (Sum.elim u v)
  simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_succ, u, v, E,
    conjTranspose_apply, Complex.add_re] at q
  have tr' := congrArg Complex.re tr
  simp [trace, Matrix.diag, Fin.sum_univ_succ] at tr'
  have last := hB.diag_nonneg (i := 2)
  linarith [Complex.nonneg_iff.mp last |>.1]

end Matrix.PhaseProjector.Examples
