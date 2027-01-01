/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Cholesky

/-!
# Nonnegative bidiagonal Cholesky factors of tridiagonal matrices

For a real symmetric positive definite input, the Cholesky theorem supplies a triangular factor
with positive diagonal. When the input
is tridiagonal, a column induction shows that the factor has no entries below the first
subdiagonal. The input's nonnegative subdiagonal then gives a nonnegative factor, including
when a subdiagonal entry vanishes and the matrix is reducible.
-/

namespace Matrix

/-- **Complete positivity of a real matrix.**

A square matrix $A$ of order $n$ is completely positive when $A=VV^{\mathsf T}$ for some
$n$-by-$k$ real matrix $V$ with nonnegative entries and some finite number $k$ of columns.

Source: L. Cao, D. McLaren and S. Plosker, *The complete positivity of symmetric tridiagonal
and pentadiagonal matrices*, Special Matrices 11 (2023), no. 1, article 20220173 (online 2022),
[DOI](https://doi.org/10.1515/spma-2022-0173), read in
[arXiv:2009.05100v3, §2.2, Definition 1, p. 3](https://arxiv.org/pdf/2009.05100v3#page=3). -/
@[expose] public def IsCompletelyPositive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (V : Matrix (Fin n) (Fin k) ℝ), (∀ i j, 0 ≤ V i j) ∧ A = V * Vᵀ

section

variable {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
  (hf : L * Lᵀ = A) (htri : L.IsLowerTriangular) (hd : ∀ i, 0 < L i i)
  (hband : ∀ i j : Fin n, j.val + 1 < i.val → A i j = 0)

include hf htri hd hband

/- Below the diagonal, only the column-`j` term contributes to the Gram entry `A i j`. -/
private lemma entry_eq_mul_diag (i j : Fin n) (hji : j < i) : A i j = L i j * L j j := by
  induction j using WellFoundedLT.induction generalizing i with
  | ind j ih =>
    rw [← hf, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    intro k _ hne
    rcases lt_or_gt_of_ne hne with hkj | hjk
    · have hki : k.val + 1 < i.val := Nat.lt_of_le_of_lt hkj hji
      have hzero := hband i k hki
      rw [ih k hkj i (hkj.trans hji)] at hzero
      rw [(mul_eq_zero.mp hzero).resolve_right (hd k).ne', zero_mul]
    · rw [htri hjk, mul_zero]

/- The lower triangular factor vanishes below its first subdiagonal. -/
private lemma factor_band (i j : Fin n) (hij : j.val + 1 < i.val) : L i j = 0 := by
  have hji : j < i := Nat.lt_trans (Nat.lt_succ_self _) hij
  have hzero := hband i j hij
  rw [entry_eq_mul_diag hf htri hd hband i j hji] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (hd j).ne'

/- A lower triangular Cholesky factor with positive diagonal of an entrywise nonnegative
tridiagonal matrix is entrywise nonnegative. -/
private lemma factor_nonneg (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ L i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [htri hij]
  · exact (hd i).le
  · apply (mul_nonneg_iff_of_pos_right (hd j)).mp
    rw [← entry_eq_mul_diag hf htri hd hband i j hji]
    exact hA i j

end

/-- **Nonnegative bidiagonal Cholesky factor of a tridiagonal matrix.**

Let $A$ be a real symmetric positive definite matrix of order $n$, with nonnegative entries
and $A_{ij}=0$ whenever $|i-j|>1$. Then $A=LL^{\mathsf T}$ for exactly one entrywise
nonnegative lower bidiagonal matrix $L$ with strictly positive diagonal. Lower bidiagonal
means $L_{ij}=0$ unless $i=j$ or $i=j+1$; the subdiagonal itself can have zeros.

Source: L. Cao, D. McLaren and S. Plosker, *The complete positivity of symmetric tridiagonal
and pentadiagonal matrices*, Special Matrices 11 (2023), no. 1, article 20220173 (online 2022),
[DOI](https://doi.org/10.1515/spma-2022-0173), read in
[arXiv:2009.05100v3, Eq. (2), p. 4; Prop. 3, pp. 6–7](https://arxiv.org/pdf/2009.05100v3#page=4).
With zero initial parameter, Eq. (2) gives columns supported on consecutive coordinates.
Proposition 3 states complete positivity. Uniqueness here follows from the ordinary Cholesky
factorization; the proof of the support and signs uses the Gram entries. -/
public theorem PosDef.existsUnique_nonneg_bidiagonal_cholesky {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hNN : ∀ i j, 0 ≤ A i j)
    (ht : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    ∃! L : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ L i j) ∧ (∀ i, 0 < L i i) ∧
        (∀ i j, i < j ∨ j.val + 1 < i.val → L i j = 0) ∧ A = L * Lᵀ := by
  obtain ⟨R, ⟨hR, hD, hgram⟩, huniq⟩ := (Matrix.cholesky_factorization A).1 hA
  let L := Rᵀ
  have hL : L.IsLowerTriangular := hR.transpose
  have hf : L * Lᵀ = A := by simpa [L] using hgram
  have hD' : ∀ i, 0 < L i i := hD
  have hb (i j : Fin n) (h : j.val + 1 < i.val) := ht i j (Or.inr h)
  have hz := factor_band hf hL hD' hb
  have hN := factor_nonneg hf hL hD' hb hNN
  refine ⟨L, ⟨hN, hD', fun i j h ↦ h.elim (fun hl ↦ hL hl) (hz i j), hf.symm⟩, ?_⟩
  rintro M ⟨_, hdiag, hband, he⟩
  have hu : Mᵀ.IsUpperTriangular := by
    intro i j h
    exact hband j i (Or.inl h)
  have eq := huniq Mᵀ ⟨hu, hdiag, by simpa using he.symm⟩
  simpa [L] using congrArg Matrix.transpose eq

/-- **Complete positivity of positive definite nonnegative tridiagonal matrices.**

If a real positive definite matrix $A$ has nonnegative entries and vanishes outside its three
central diagonals, then $A$ is completely positive: it is the Gram matrix $VV^{\mathsf T}$ of
an entrywise nonnegative real matrix $V$. The Cholesky factor supplies a square witness.

Source: L. Cao, D. McLaren and S. Plosker, *The complete positivity of symmetric tridiagonal
and pentadiagonal matrices*, Special Matrices 11 (2023), no. 1, article 20220173 (online 2022),
[DOI](https://doi.org/10.1515/spma-2022-0173), read in
[arXiv:2009.05100v3, §2.2, Proposition 3, pp. 6–7](https://arxiv.org/pdf/2009.05100v3#page=6).
The authors note that this is a special case of [7, Corollary 4.11] (not consulted here). -/
public theorem PosDef.isCompletelyPositive_of_tridiagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hNN : ∀ i j, 0 ≤ A i j)
    (ht : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    A.IsCompletelyPositive := by
  obtain ⟨L, ⟨hL, _, _, hGram⟩, _⟩ := hA.existsUnique_nonneg_bidiagonal_cholesky hNN ht
  exact ⟨n, L, hL, hGram⟩

end Matrix
