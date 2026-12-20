/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Algebra.Group.Conj

/-!
# Realizing the nilpotent Jordan forms of two products

For equal block sizes take a nilpotent Jordan block and an identity matrix. For adjacent sizes,
combine the projection dropping the first coordinate with the inclusion that appends a zero last
coordinate. The resulting two rectangular matrices yield the superdiagonal shift in both orders.
These choices can be made independently on each matched pair of blocks.
-/

public section

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock jordanBlock_apply)

namespace Matrix

variable {K : Type*} [Field K]

private lemma flanders_adjacent_blocks (k : ℕ) :
    ∃ (A : Matrix (Fin k) (Fin (k + 1)) K) (B : Matrix (Fin (k + 1)) (Fin k) K),
      A * B = jordanBlock k 0 ∧ B * A = jordanBlock (k + 1) 0 := by
  let A : Matrix (Fin k) (Fin (k + 1)) K := of fun i j => if i.succ = j then 1 else 0
  let B : Matrix (Fin (k + 1)) (Fin k) K := of fun i j => if i = j.castSucc then 1 else 0
  refine ⟨A, B, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_eq_single j.castSucc]
    · simp [A, B, jordanBlock_apply, Fin.ext_iff]
    · intro x hx; simp [B, hx]
  · ext i j
    induction i using Fin.lastCases with
    | last =>
      have h (t : Fin k) : Fin.last k ≠ t.castSucc := fun he => by
        have hh := congrArg Fin.val he; simp at hh; omega
      have hj : k + 1 ≠ j.val := by omega
      simp [Matrix.mul_apply, B, h, jordanBlock_apply, hj]
    | cast i =>
      rw [Matrix.mul_apply, Fintype.sum_eq_single i]
      · simp [A, B, jordanBlock_apply, Fin.ext_iff]
      · intro t ht; simp [B, Ne.symm ht]

private lemma flanders_block_pair (p q : ℕ) (hp : p ≤ q + 1) (hq : q ≤ p + 1) :
    ∃ (A : Matrix (Fin p) (Fin q) K) (B : Matrix (Fin q) (Fin p) K),
      A * B = jordanBlock p 0 ∧ B * A = jordanBlock q 0 := by
  rcases lt_trichotomy p q with h | rfl | h
  · obtain rfl : q = p + 1 := by omega
    exact flanders_adjacent_blocks p
  · exact ⟨jordanBlock p 0, 1, Matrix.mul_one _, Matrix.one_mul _⟩
  · obtain rfl : p = q + 1 := by omega
    obtain ⟨B, A, hB, hA⟩ := flanders_adjacent_blocks (K := K) q
    exact ⟨A, B, hA, hB⟩

/-- **Flanders's realization theorem for nilpotent products.** Suppose $P$ and $Q$ are similar
over a field to direct sums of nilpotent Jordan blocks with respective sizes $p_i$ and $q_i$.
If $|p_i-q_i|\le1$ for every matched pair, then there are rectangular matrices $A,B$ with
$AB=P$ and $BA=Q$. A block of size zero contributes no coordinates, so a size-one block may
be paired with a missing block. Each similarity uses the coordinates of its own matrix.

Source: R. A. Lippert and G. Strang, *The Jordan forms of AB and BA*, Electron. J. Linear
Algebra 18 (2009), 281–288 (https://doi.org/10.13001/1081-3810.1313), Theorem 3.3 and its
construction, pp. 286–287, and Corollary 3.4, p. 287, for transport by separate similarities
(https://journals.uwyo.edu/index.php/ela/article/download/627/627#page=6), over any field. The
formulation for any finite labeling of matched blocks, rather than sorted partitions, including
empty families, is derived here. -/
theorem exists_mul_swap_of_nilpotent_jordan_blocks {ι m n : Type*}
    [Finite ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p q : ι → ℕ) (h : ∀ i, p i ≤ q i + 1 ∧ q i ≤ p i + 1)
    (e : (Σ i, Fin (p i)) ≃ m) (f : (Σ i, Fin (q i)) ≃ n)
    (P : Matrix m m K) (Q : Matrix n n K)
    (hP : IsConj ((blockDiagonal' (fun i => jordanBlock (p i) (0 : K))).reindex e e) P)
    (hQ : IsConj ((blockDiagonal' (fun i => jordanBlock (q i) (0 : K))).reindex f f) Q) :
    ∃ (A : Matrix m n K) (B : Matrix n m K), A * B = P ∧ B * A = Q := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose a b ha hb using fun i => flanders_block_pair (K := K) (p i) (q i) (h i).1 (h i).2
  let A := (blockDiagonal' a).reindex e f
  let B := (blockDiagonal' b).reindex f e
  have hAB : A * B = (blockDiagonal' (fun i => jordanBlock (p i) (0 : K))).reindex e e := by
    change (blockDiagonal' a).submatrix e.symm f.symm *
      (blockDiagonal' b).submatrix f.symm e.symm = _
    rw [submatrix_mul_equiv, ← blockDiagonal'_mul]; simp_rw [ha]; rfl
  have hBA : B * A = (blockDiagonal' (fun i => jordanBlock (q i) (0 : K))).reindex f f := by
    change (blockDiagonal' b).submatrix f.symm e.symm *
      (blockDiagonal' a).submatrix e.symm f.symm = _
    rw [submatrix_mul_equiv, ← blockDiagonal'_mul]; simp_rw [hb]; rfl
  -- Carry both products to the prescribed coordinates with the same two factors.
  obtain ⟨S, hS⟩ := hP
  obtain ⟨T, hT⟩ := hQ
  rw [← hAB] at hS
  rw [← hBA] at hT
  refine ⟨(S : Matrix m m K) * A * (↑T⁻¹ : Matrix n n K),
    (T : Matrix n n K) * B * (↑S⁻¹ : Matrix m m K), ?_, ?_⟩
  · calc _ = ((S : Matrix m m K) * (A * B)) * (↑S⁻¹ : Matrix m m K) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (↑T⁻¹ : Matrix n n K) (T : Matrix n n K)
                (B * (↑S⁻¹ : Matrix m m K)), T.inv_mul, Matrix.one_mul]
      _ = P := by rw [hS.eq, Matrix.mul_assoc, S.mul_inv, Matrix.mul_one]
  · calc _ = ((T : Matrix n n K) * (B * A)) * (↑T⁻¹ : Matrix n n K) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (↑S⁻¹ : Matrix m m K) (S : Matrix m m K)
                (A * (↑T⁻¹ : Matrix n n K)), S.inv_mul, Matrix.one_mul]
      _ = Q := by rw [hT.eq, Matrix.mul_assoc, T.mul_inv, Matrix.mul_one]

end Matrix
