/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Finset.Insert
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expected squared projection error under column volume sampling

Appending a column multiplies the current Gram determinant by the squared distance to the
selected span. This identity holds even at a singular selection. Summing it counts each
selection of size $k+1$ exactly $k+1$ times, giving an exact expectation, not a tail bound.
-/

public section

namespace Matrix
namespace ColumnVolume

variable {m n : ℕ}

private abbrev cols (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :=
  A.submatrix id (fun j : S ↦ (j : Fin n))
private noncomputable abbrev vol (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :=
  ((cols A S)ᵀ * cols A S).det

-- Remove the selected component of the last column by a determinant-one shear.
private lemma append_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix (Fin m) ι ℝ) (X : Matrix (Fin m) PUnit.{1} ℝ) :
    ((fromCols C X)ᵀ * fromCols C X).det =
      (Cᵀ * C).det * ∑ i, (X i PUnit.unit - (C * C.moorePenrose * X) i PUnit.unit) ^ 2 := by
  let W := C.moorePenrose * X
  let R := X - C * W
  let E := fromCols C R
  let H := fromBlocks (1 : Matrix ι ι ℝ) W (0 : Matrix PUnit.{1} ι ℝ)
    (1 : Matrix PUnit.{1} PUnit.{1} ℝ)
  have dh : H.det = 1 := by simp [H]
  have shear : E * H = fromCols C X := by
    simp only [E, H, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, R,
      add_sub_cancel]
  have pen := isMoorePenroseInverse_moorePenrose C
  have ortho : Cᵀ * R = 0 := by
    have eq := congrArg transpose pen.1
    rw [transpose_mul, pen.2.2.1, ← Matrix.mul_assoc] at eq
    change Cᵀ * (X - C * (C.moorePenrose * X)) = 0
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, sub_self]
  calc
    _ = (Eᵀ * E).det := by
      rw [← shear, transpose_mul, ← Matrix.mul_assoc, det_mul, Matrix.mul_assoc, det_mul,
        det_transpose, dh, one_mul, mul_one]
    _ = (Cᵀ * C).det * (Rᵀ * R).det := by
      change ((fromCols C R)ᵀ * fromCols C R).det = _
      rw [transpose_fromCols, fromRows_mul_fromCols, ortho, det_fromBlocks_zero₁₂]
    _ = _ := by
      rw [det_unique (Rᵀ * R)]; congr 1
      change (∑ i, R i PUnit.unit * R i PUnit.unit) = _
      simp only [R, W, Matrix.mul_assoc, pow_two]; rfl

private lemma per_column (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (j : Fin n) :
    vol A S * (∑ i, ((A - cols A S * (cols A S).moorePenrose * A) i j) ^ 2) =
      if j ∉ S then vol A (insert j S) else 0 := by
  classical
  let C := cols A S
  let X : Matrix (Fin m) PUnit.{1} ℝ := of fun i _ ↦ A i j
  by_cases hj : j ∈ S
  · rw [ite_eq_right (not_not.mpr hj)]
    have same (i : Fin m) : (C * C.moorePenrose * A) i j = A i j :=
      congrArg (fun M : Matrix (Fin m) S ℝ ↦ M i ⟨j, hj⟩) (isMoorePenroseInverse_moorePenrose C).1
    change _ * (∑ i, (A i j - (C * C.moorePenrose * A) i j) ^ 2) = 0
    simp only [same, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
  · rw [ite_eq_left hj]
    let e : (insert j S : Finset (Fin n)) ≃ S ⊕ PUnit.{1} :=
      (Finset.subtypeInsertEquivOption hj).trans (Equiv.optionEquivSumPUnit _)
    have eq : (fromCols C X).submatrix id e = cols A (insert j S) := by
      ext i a
      obtain ⟨b, rfl⟩ := e.symm.surjective a
      change fromCols C X i (e (e.symm b)) = A i (e.symm b).val
      rw [e.apply_symm_apply]; cases b <;> rfl
    have g : ((fromCols C X)ᵀ * fromCols C X).submatrix e e =
        (cols A (insert j S))ᵀ * cols A (insert j S) := by rw [← eq]; rfl
    calc
      _ = ((fromCols C X)ᵀ * fromCols C X).det := (append_gram C X).symm
      _ = _ := by rw [← det_submatrix_equiv_self e, g]

private lemma sum_insert (k : ℕ) (v : Finset (Fin n) → ℝ) :
    (∑ S ∈ Finset.univ.powersetCard k, ∑ j : Fin n, if j ∉ S then v (insert j S) else 0) =
      (k + 1 : ℝ) * ∑ T ∈ Finset.univ.powersetCard (k + 1), v T := by
  classical
  have exchange (j : Fin n) :
      (∑ S ∈ Finset.univ.powersetCard k, if j ∉ S then v (insert j S) else 0) =
      ∑ T ∈ Finset.univ.powersetCard (k + 1), if j ∈ T then v T else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij' (insert j) (fun T ↦ T.erase j)
    · intro S hs; obtain ⟨hk, hj⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.mp hk).2]⟩,
        Finset.mem_insert_self ..⟩
    · intro T ht; obtain ⟨hc, hj⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp⟩
      rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.mp hc).2]; omega
    · intro S hs; exact Finset.erase_insert (Finset.mem_filter.mp hs).2
    · intro T ht; exact Finset.insert_erase (Finset.mem_filter.mp ht).2
    · intros; rfl
  rw [Finset.sum_comm]; simp_rw [exchange]; rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro T ht
  rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp ht).2]
  norm_cast

private lemma positive_selection (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (h : k ≤ A.rank) :
    ∃ S : Finset (Fin n), S.card = k ∧ 0 < vol A S := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp [vol, det_isEmpty]⟩
  | succ t ih =>
    obtain ⟨S, hc, hp⟩ := ih (by omega)
    let C := cols A S
    have neq : A ≠ C * C.moorePenrose * A := by
      intro eq; have bound := rank_mul_le_left C (C.moorePenrose * A)
      rw [← Matrix.mul_assoc, ← eq] at bound
      have size := rank_le_card_width C
      rw [Fintype.card_coe, hc] at size; omega
    obtain ⟨i, j, ne⟩ : ∃ i j, (A - C * C.moorePenrose * A) i j ≠ 0 := by
      by_contra! z
      exact neq (sub_eq_zero.mp (Matrix.ext z))
    have nz : 0 < ∑ a, ((A - C * C.moorePenrose * A) a j) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero ne⟩
    have good := mul_pos hp nz
    rw [per_column] at good
    by_cases hj : j ∈ S
    · simp [hj] at good
    · exact ⟨insert j S, by rw [Finset.card_insert_of_notMem hj, hc], by simpa [hj] using good⟩

end ColumnVolume

open ColumnVolume in
/-- **Expected squared Frobenius projection error under column volume sampling.**
Select $k$ columns $C=A_{:,S}$ of a real matrix $A$ with probability proportional to
$\det(C^TC)$. Every weight is nonnegative. For $k\le\operatorname{rank}A$, the total weight
$Z_k$ is positive, and the mean squared Frobenius error of $CC^\dagger A$ is exactly
$(k + 1)Z_{k+1}/Z_k$, where $Z_j$ sums the $j$-column Gram determinants.

Source: A. Deshpande, L. Rademacher, S. Vempala and G. Wang, *Matrix Approximation and Projective
Clustering via Volume Sampling*, Theory of Computing 2 (2006), 225–247, proof of Theorem 1.3,
(3.1)–(3.3), p. 235 and the expectation display on p. 236, doi:10.4086/toc.2006.v002a012
(https://theoryofcomputing.org/articles/v002a012/v002a012.pdf). This is the transposed row
formula with Gram determinants in place of squared simplex volumes; the $k=0$ case is derived
here. -/
theorem volume_sampling_column_projection_error {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ A.rank) :
    let C := fun S : Finset (Fin n) ↦ A.submatrix id (fun j : S ↦ (j : Fin n))
    let W := fun S ↦ ((C S)ᵀ * C S).det
    let Z := fun t ↦ ∑ S ∈ Finset.univ.powersetCard t, W S
    let error := fun S ↦ ∑ i, ∑ j, ((A - C S * (C S).moorePenrose * A) i j) ^ 2
    (∀ S, 0 ≤ W S) ∧ 0 < Z k ∧ (∑ S ∈ Finset.univ.powersetCard k, W S * error S) / Z k =
      (k + 1 : ℝ) * Z (k + 1) / Z k := by
  intro C W Z error
  obtain ⟨S, hs, hp⟩ := positive_selection A hk
  have nonneg (T : Finset (Fin n)) : 0 ≤ W T := by
    have psd := posSemidef_conjTranspose_mul_self (C T)
    simpa only [conjTranspose_eq_transpose_of_trivial] using psd.det_nonneg
  refine ⟨nonneg, Finset.sum_pos' (fun T _ ↦ nonneg T)
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, hp⟩, ?_⟩
  congr 1
  calc
    _ = ∑ S ∈ Finset.univ.powersetCard k, ∑ j : Fin n, if j ∉ S then W (insert j S) else 0 := by
      apply Finset.sum_congr rfl; intro S _; dsimp only [error]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ per_column A S j
    _ = _ := sum_insert k W

end Matrix
