/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.KronReduction
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for weakly chained diagonal dominance and Kron reduction

* `!![1, 0; -1, 1]` is weakly but not strictly diagonally dominant by columns (its first column
  has off-diagonal norm `1 = |1|`), so the strict criterion does not apply; its first column
  reaches the strictly dominant second one through the entry `-1`, so it is nonsingular, and as a
  Z-matrix with column sums `0, 1` it is a nonsingular M-matrix.
* The chain hypothesis cannot be dropped: every column of the Laplacian `!![1, -1; -1, 1]` is
  weakly dominant, none strictly, and its determinant is `0`.
* Kron reduction of the path `0 → m → 1` with rates `a, b > 0`, eliminating `m`: the reduced
  column Laplacian is `!![a, 0; -a, 0]`, the single edge `0 → 1` with rate `a`.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.KronReduction

open _root_.Matrix Finset Relation

/-- The off-diagonal norms of a column of a `2 × 2` matrix. -/
private theorem sum_erase_fin_two {K : Type*} [NormedField K] (A : Matrix (Fin 2) (Fin 2) K)
    (k : Fin 2) : ∑ i ∈ univ.erase k, ‖A i k‖ = ‖A (1 - k) k‖ := by
  fin_cases k <;> simp [sum_erase_eq_sub, Fin.sum_univ_two]

/-- A weakly, not strictly, column-dominant matrix with a chain to a strictly dominant column. -/
private def chained : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]

/-- The first column of `chained` is not strictly dominant. -/
example : ¬∑ i ∈ univ.erase (0 : Fin 2), ‖chained i 0‖ < ‖chained 0 0‖ := by
  rw [sum_erase_fin_two]
  norm_num [chained]

/-- The chained criterion shows that `chained` is nonsingular. -/
example : chained.det ≠ 0 := by
  refine det_ne_zero_of_sum_col_le_diag_of_reach (fun k => ?_) (fun k => ⟨1, ?_, ?_⟩)
  · rw [sum_erase_fin_two]
    fin_cases k <;> norm_num [chained]
  · fin_cases k
    · exact ReflTransGen.single (by norm_num [chained])
    · exact ReflTransGen.refl
  · rw [sum_erase_fin_two]
    norm_num [chained]

/-- `chained` is a nonsingular M-matrix, so its inverse is entrywise nonnegative. -/
example : chained.IsNonsingularMMatrix ∧ ∀ i j, 0 ≤ chained⁻¹ i j := by
  have hZ : chained.IsZMatrix := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [chained] at hij ⊢
  have hM : chained.IsNonsingularMMatrix := by
    refine hZ.isNonsingularMMatrix_of_reach (fun j => ?_) (fun k => ⟨1, ?_, ?_⟩)
    · fin_cases j <;> norm_num [chained, Fin.sum_univ_two]
    · fin_cases k
      · exact ReflTransGen.single (by norm_num [chained])
      · exact ReflTransGen.refl
    · norm_num [chained, Fin.sum_univ_two]
  exact ⟨hM, hM.inv_nonneg⟩

/-- Without a chain to a strictly dominant column the conclusion fails: every column of
`!![1, -1; -1, 1]` is weakly dominant, and its determinant vanishes. -/
example : (∀ k, ∑ i ∈ univ.erase k, ‖(!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i k‖ =
      ‖(!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) k k‖) ∧
    (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  refine ⟨fun k => ?_, by norm_num [det_fin_two]⟩
  rw [sum_erase_fin_two]
  fin_cases k <;> norm_num

/-- For `a, b > 0`, the column Laplacian of the path `0 → m → 1` with rates `a` and `b`, the
complexes `0, 1` retained and `m` eliminated. -/
private def path (a b : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![a, 0; 0, 0] !![0; -b] !![-a, 0] !![b]

private theorem path_isZMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (path a b).IsZMatrix := by
  rintro (i | i) (j | j) hij <;> fin_cases i <;> fin_cases j <;>
    simp_all [path] <;> linarith

private theorem path_sum_col (a b : ℝ) (j : Fin 2 ⊕ Fin 1) : ∑ i, path a b i j = 0 := by
  rcases j with j | j <;> fin_cases j <;> simp [path, Fintype.sum_sum_type, Fin.sum_univ_two]

private theorem path_escape {a b : ℝ} (hb : 0 < b) (e : Fin 1) :
    ∃ r : Fin 2, ReflTransGen (fun x y => path a b y x < 0) (Sum.inr e) (Sum.inl r) := by
  refine ⟨1, ReflTransGen.single ?_⟩
  fin_cases e
  simpa [path] using hb

/-- For `a, b > 0`, the Kron reduction of `path a b` is the column Laplacian of the edge `0 → 1`
with rate `a`, and `kronReduction_of_reach` applies to it. -/
example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (path a b).toBlocks₁₁ - (path a b).toBlocks₁₂ * (path a b).toBlocks₂₂⁻¹ *
      (path a b).toBlocks₂₁ = !![a, 0; -a, 0] ∧
    (path a b).toBlocks₂₂.IsNonsingularMMatrix := by
  have hinv : (!![b] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![b⁻¹] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [hb.ne']
  refine ⟨?_, (kronReduction_of_reach (path_isZMatrix ha hb) (path_sum_col a b)
    (path_escape hb)).1⟩
  simp only [path, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb.ne']

end MathlibExtTest.LinearAlgebra.Matrix.KronReduction
