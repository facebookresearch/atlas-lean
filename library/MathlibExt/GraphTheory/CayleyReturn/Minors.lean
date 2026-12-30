/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Evaluation minors under averaging

Take real matrices `U` of size `d × n` and `F` of size `n × d` with `n > 0`. If the entries of
`U` have absolute value at most `1 / n` and every selection of `d` rows of `F` has determinant
of absolute value at most `K ≥ 0`, then `|det (U F)| * b ≤ K` for every real `b` with `b² ≤ d!`.
-/

public section

open Matrix Finset

namespace MathlibExt.GraphTheory.CayleyReturn

variable {d n : ℕ}

private lemma gram_bound (U : Matrix (Fin d) (Fin n) ℝ) (hn : 0 < n)
    (hU : ∀ i j, |U i j| ≤ 1 / (n : ℝ)) : (U * Uᵀ).det ≤ (1 / (n : ℝ)) ^ d := by
  have hp : (U * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose U
  refine hp.det_le_prod_diag.trans ?_
  refine le_trans (b := ∏ _ : Fin d, 1 / (n : ℝ)) ?_ (by simp)
  apply Finset.prod_le_prod₀ (fun _ _ ↦ hp.diag_nonneg)
  intro i _
  simp only [Matrix.mul_apply, transpose_apply, ← sq]
  calc
    _ ≤ ∑ _ : Fin n, (1 / (n : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hU i j) _
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Let `n > 0` and `K ≥ 0`. Suppose the entries of a real `d × n` matrix `U` have absolute
value at most `1 / n`. For a real `n × d` matrix `F`, assume that selecting any `d` rows,
allowing repetitions, gives a determinant of absolute value at most `K`. Then
`|det (U F)| * b ≤ K` for every real `b` satisfying `b² ≤ d!`. -/
theorem det_average_le (U : Matrix (Fin d) (Fin n) ℝ) (F : Matrix (Fin n) (Fin d) ℝ)
    (hn : 0 < n) (hU : ∀ i j, |U i j| ≤ 1 / (n : ℝ)) {K b : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x : Fin d → Fin n, |(F.submatrix x id).det| ≤ K)
    (hb : b ^ 2 ≤ d.factorial) : |(U * F).det| * b ≤ K := by
  let I := Set.powersetCard (Fin n) d
  let e := fun s : I ↦ Set.powersetCard.ofFinEmbEquiv.symm s
  let u := fun s : I ↦ (U.submatrix id (e s)).det
  let f := fun s : I ↦ (F.submatrix (e s) id).det
  have hu : ∑ s, u s ^ 2 ≤ (1 / (n : ℝ)) ^ d := by
    simpa only [gram_det_eq_sum_minors] using gram_bound U hn hU
  have hf : (∑ s, f s ^ 2) * b ^ 2 ≤ (n : ℝ) ^ d * K ^ 2 := by
    have hc : Fintype.card I = n.choose d := by
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
    calc
      _ ≤ (∑ _ : I, K ^ 2) * (d.factorial : ℝ) := by
        refine mul_le_mul (sum_le_sum ?_) hb (sq_nonneg _) (by positivity)
        intro s _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF (e s)) _
      _ = (n.choose d : ℝ) * K ^ 2 * d.factorial := by
        rw [sum_const, card_univ, hc, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ d / d.factorial) * K ^ 2 * d.factorial := by
        gcongr
        exact Nat.choose_le_pow_div d n
      _ = _ := by have := Nat.factorial_pos d; field_simp
  have hdet : (U * F).det = ∑ s, u s * f s := det_mul_eq_sum_minors U F
  apply le_of_sq_le_sq _ hK
  rw [mul_pow, sq_abs, hdet]
  calc
    _ ≤ ((∑ s, u s ^ 2) * ∑ s, f s ^ 2) * b ^ 2 := by
      gcongr
      exact sum_mul_sq_le_sq_mul_sq _ u f
    _ ≤ (1 / (n : ℝ)) ^ d * ((n : ℝ) ^ d * K ^ 2) := by rw [mul_assoc]; gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow,
      one_mul]

end MathlibExt.GraphTheory.CayleyReturn
