/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianMatrixNormMaxColumn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Examples for the Gaussian matrix and its largest column

The entries on opposite sides of the diagonal use the same Gaussian coordinate.
The column norm uses a Euclidean length, not the largest individual entry.
-/

open MathlibExt.Probability.GaussianMatrixNormMaxColumnAMR27Problem0402Wanted

example (g : Fin 2 → Fin 2 → ℝ) :
    gaussianMatrix (fun _ _ => (-2 : ℝ)) g 1 0 = -2 * g 0 1 := by rfl

example : maxColumnNorm (d := 2) (fun i _ => if i = 0 then 3 else 4) = 5 := by
  have h : Real.sqrt (∑ i : Fin 2, ((if i = 0 then 3 else 4 : ℝ)) ^ 2) = 5 := by
    calc
      _ = Real.sqrt ((5 : ℝ) ^ 2) := by congr 1; norm_num [Fin.sum_univ_two]
      _ = 5 := Real.sqrt_sq (by norm_num)
  unfold maxColumnNorm
  simp only [h, ciSup_const]

open scoped Matrix.Norms.L2Operator

-- On diagonal profiles the two norms agree for each sample, even in dimension zero.
example {d : ℕ} (w : Fin d → ℝ) (g : Fin d → Fin d → ℝ) :
    ‖gaussianMatrix (Matrix.diagonal w) g‖ =
      maxColumnNorm (gaussianMatrix (Matrix.diagonal w) g) := by
  let z := fun i => w i * g i i
  have h : gaussianMatrix (Matrix.diagonal w) g = Matrix.diagonal z := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [gaussianMatrix, z]
    · simp [gaussianMatrix, hij]
  have hcol (k : Fin d) : Real.sqrt (∑ i, (Matrix.diagonal z) i k ^ 2) = |z k| := by
    simp [Matrix.diagonal_apply, ite_pow, Real.sqrt_sq_eq_abs]
  rw [h, Matrix.l2_opNorm_diagonal, maxColumnNorm]
  simp_rw [hcol]
  cases isEmpty_or_nonempty (Fin d) with
  | inl h => simp [Subsingleton.elim z 0]
  | inr h =>
    have hn : 0 ≤ ⨆ k, |z k| := (abs_nonneg _).trans
      (Finite.le_ciSup (fun k => |z k|) (Classical.arbitrary (Fin d)))
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg hn).2 fun i => Finite.le_ciSup (fun j => |z j|) i
    · exact ciSup_le fun i => norm_le_pi_norm z i

example : gaussianMatrixNormLeMaxColumn := gaussianMatrixNormLeMaxColumn_holds
