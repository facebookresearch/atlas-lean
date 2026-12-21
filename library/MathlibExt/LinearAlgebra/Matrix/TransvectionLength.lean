/-
Copyright (c) 2021 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
/-
Modifications copyright (c) 2026 Meta Platforms, Inc. and affiliates.
-/
/-
Adapted from `Mathlib/LinearAlgebra/Matrix/Transvection.lean` (Mathlib, at the version
`lake-manifest.json` pins, v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; public
source: https://github.com/leanprover-community/mathlib4). The original copyright, author and
Apache License 2.0 notice is retained above. Modification notice: the private lemmas below restate
`Matrix.Pivot.exists_isTwoBlockDiagonal_of_ne_zero`,
`Matrix.Pivot.exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec`,
`Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal_induction`,
`Matrix.Pivot.reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal`,
`Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal_aux` and
`Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal`, and
`exists_list_transvec_mul_diagonal_mul_list_transvec_length_le` restates
`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, each also bounding the lengths
of its lists of transvections, with Mathlib's proofs extended to record those lengths. The total
count `N²` of `exists_list_transvec_mul_diagonal_mul_list_transvec_length_le` and the corollary over
`ZMod 2`, `exists_list_transvec_prod_eq_length_le_of_det_ne_zero`, are new.
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Counting the transvections of Gauss's pivot algorithm

Mathlib's `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec` writes every square
matrix `M` over a field as `M = L * D * L'`, with `D` diagonal and `L` and `L'` products of
transvections, by a variant of Gauss's pivot algorithm. This file counts the transvections that
the algorithm uses: for a matrix indexed by a finite type of cardinality `N`, at most `N²` in all.
Over `ZMod 2`, the diagonal factor of a matrix with nonzero determinant is the identity, so such a
matrix is a product of at most `N²` transvections.

## Main results

* `exists_list_transvec_mul_diagonal_mul_list_transvec_length_le`: every square matrix over a
  field is `t₁ ⋯ tₖ * D * t'₁ ⋯ t'ₗ`, with `D` diagonal, transvections `tᵢ` and `t'ⱼ`, and
  `k + l ≤ N²`.
* `exists_list_transvec_prod_eq_length_le_of_det_ne_zero`: every matrix over `ZMod 2` with nonzero
  determinant is a product of at most `N²` transvections.

## Implementation notes

The proofs follow Mathlib's induction on the size of the matrix and record the lengths of the
lists: making the last row and column of an `(r + 1) × (r + 1)` matrix vanish, except for its
diagonal entry, takes at most `2r + 1` transvections, and `∑_{r < N} (2r + 1) = N²`.
-/

public section

open Matrix Matrix.Pivot Matrix.TransvectionStruct Sum Unit

namespace MathlibExt.LinearAlgebra.Matrix.TransvectionLength

variable {𝕜 : Type*} [Field 𝕜]

section Pivot

variable {r : ℕ}

-- `Matrix.Pivot.exists_isTwoBlockDiagonal_of_ne_zero`, with lengths.
private theorem exists_isTwoBlockDiagonal_of_ne_zero_length
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) 𝕜) (hM : M (inr unit) (inr unit) ≠ 0) :
    ∃ L L' : List (TransvectionStruct (Fin r ⊕ Unit) 𝕜), L.length = r ∧ L'.length = r ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod) := by
  let L : List (TransvectionStruct (Fin r ⊕ Unit) 𝕜) :=
    List.ofFn fun i : Fin r =>
      ⟨inl i, inr unit, by simp, -M (inl i) (inr unit) / M (inr unit) (inr unit)⟩
  let L' : List (TransvectionStruct (Fin r ⊕ Unit) 𝕜) :=
    List.ofFn fun i : Fin r =>
      ⟨inr unit, inl i, by simp, -M (inr unit) (inl i) / M (inr unit) (inr unit)⟩
  refine ⟨L, L', by simp [L], by simp [L'], ?_⟩
  have A : L.map toMatrix = listTransvecCol M := by simp [L, listTransvecCol, Function.comp_def]
  have B : L'.map toMatrix = listTransvecRow M := by simp [L', listTransvecRow, Function.comp_def]
  rw [A, B]
  exact isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M hM

-- `Matrix.Pivot.exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec`, with lengths.
private theorem exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec_length
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) 𝕜) :
    ∃ L L' : List (TransvectionStruct (Fin r ⊕ Unit) 𝕜), L.length + L'.length ≤ 2 * r + 1 ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod) := by
  by_cases H : IsTwoBlockDiagonal M
  · exact ⟨[], [], by simp, by simpa using H⟩
  by_cases hM : M (inr unit) (inr unit) = 0; swap
  · obtain ⟨L, L', hL, hL', h⟩ := exists_isTwoBlockDiagonal_of_ne_zero_length M hM
    exact ⟨L, L', by omega, h⟩
  simp only [not_and_or, IsTwoBlockDiagonal, toBlocks₁₂, toBlocks₂₁, ← Matrix.ext_iff] at H
  have : ∃ i : Fin r, M (inl i) (inr unit) ≠ 0 ∨ M (inr unit) (inl i) ≠ 0 := by
    rcases H with H | H
    · contrapose! H
      rintro i ⟨⟩
      exact (H i).1
    · contrapose! H
      rintro ⟨⟩ j
      exact (H j).2
  rcases this with ⟨i, h | h⟩
  · let M' := transvection (inr Unit.unit) (inl i) 1 * M
    have hM' : M' (inr unit) (inr unit) ≠ 0 := by simpa [M', hM]
    obtain ⟨L, L', hL, hL', hLL'⟩ := exists_isTwoBlockDiagonal_of_ne_zero_length M' hM'
    rw [Matrix.mul_assoc] at hLL'
    refine ⟨L ++ [⟨inr unit, inl i, by simp, 1⟩], L', by simp; omega, ?_⟩
    simp only [List.map_append, List.prod_append, Matrix.mul_one, toMatrix_mk, List.prod_cons,
      List.prod_nil, List.map, Matrix.mul_assoc (L.map toMatrix).prod]
    exact hLL'
  · let M' := M * transvection (inl i) (inr unit) 1
    have hM' : M' (inr unit) (inr unit) ≠ 0 := by simpa [M', hM]
    obtain ⟨L, L', hL, hL', hLL'⟩ := exists_isTwoBlockDiagonal_of_ne_zero_length M' hM'
    refine ⟨L, ⟨inl i, inr unit, by simp, 1⟩::L', by simp; omega, ?_⟩
    simp only [← Matrix.mul_assoc, toMatrix_mk, List.prod_cons, List.map]
    rw [Matrix.mul_assoc (L.map toMatrix).prod]
    exact hLL'

-- `Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal_induction`, with lengths.
private theorem exists_list_transvec_mul_mul_list_transvec_eq_diagonal_induction_length
    (IH : ∀ M : Matrix (Fin r) (Fin r) 𝕜,
        ∃ (L₀ L₀' : List (TransvectionStruct (Fin r) 𝕜)) (D₀ : Fin r → 𝕜),
          L₀.length + L₀'.length ≤ r ^ 2 ∧
            (L₀.map toMatrix).prod * M * (L₀'.map toMatrix).prod = diagonal D₀)
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) 𝕜) :
    ∃ (L L' : List (TransvectionStruct (Fin r ⊕ Unit) 𝕜)) (D : Fin r ⊕ Unit → 𝕜),
      L.length + L'.length ≤ (r + 1) ^ 2 ∧
        (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  obtain ⟨L₁, L₁', hlen₁, hM⟩ :=
    exists_isTwoBlockDiagonal_list_transvec_mul_mul_list_transvec_length M
  let M' := (L₁.map toMatrix).prod * M * (L₁'.map toMatrix).prod
  let M'' := toBlocks₁₁ M'
  obtain ⟨L₀, L₀', D₀, hlen₀, h₀⟩ := IH M''
  set c := M' (inr unit) (inr unit)
  refine ⟨L₀.map (sumInl Unit) ++ L₁, L₁' ++ L₀'.map (sumInl Unit),
      Sum.elim D₀ fun _ => M' (inr unit) (inr unit), ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    have : (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) := by ring
    omega
  suffices (L₀.map (toMatrix ∘ sumInl Unit)).prod * M' * (L₀'.map (toMatrix ∘ sumInl Unit)).prod =
      diagonal (Sum.elim D₀ fun _ => c) by
    simpa [M', c, Matrix.mul_assoc]
  have : M' = fromBlocks M'' 0 0 (diagonal fun _ => c) := by
    rw [← fromBlocks_toBlocks M', hM.1, hM.2]
    rfl
  rw [this]
  simp [h₀]

end Pivot

-- `Matrix.Pivot.reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal`, with lengths.
private theorem reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (M : Matrix p p 𝕜) (e : p ≃ n) (k : ℕ)
    (H : ∃ (L L' : List (TransvectionStruct n 𝕜)) (D : n → 𝕜), L.length + L'.length ≤ k ∧
        (L.map toMatrix).prod * Matrix.reindexAlgEquiv 𝕜 _ e M * (L'.map toMatrix).prod =
          diagonal D) :
    ∃ (L L' : List (TransvectionStruct p 𝕜)) (D : p → 𝕜), L.length + L'.length ≤ k ∧
      (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  obtain ⟨L₀, L₀', D₀, hlen, h₀⟩ := H
  refine ⟨L₀.map (reindexEquiv e.symm), L₀'.map (reindexEquiv e.symm), D₀ ∘ e,
    by simpa using hlen, ?_⟩
  have : M = reindexAlgEquiv 𝕜 _ e.symm (reindexAlgEquiv 𝕜 _ e M) := by simp
  rw [this]
  simp_rw [List.map_map, toMatrix_reindexEquiv_prod, ← map_mul, h₀]
  simp

-- `Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal_aux`, with lengths.
private theorem exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length_aux (n : Type)
    [Fintype n] [DecidableEq n] (M : Matrix n n 𝕜) :
    ∃ (L L' : List (TransvectionStruct n 𝕜)) (D : n → 𝕜),
      L.length + L'.length ≤ Fintype.card n ^ 2 ∧
        (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  suffices ∀ cn, Fintype.card n = cn →
      ∃ (L L' : List (TransvectionStruct n 𝕜)) (D : n → 𝕜), L.length + L'.length ≤ cn ^ 2 ∧
        (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D by exact this _ rfl
  intro cn hn
  induction cn generalizing n M with
  | zero =>
    refine ⟨List.nil, List.nil, fun _ => 1, by simp, ?_⟩
    ext i j
    rw [Fintype.card_eq_zero_iff] at hn
    exact hn.elim' i
  | succ r IH =>
    have e : n ≃ Fin r ⊕ Unit := by
      refine Fintype.equivOfCardEq ?_
      rw [hn]
      rw [@Fintype.card_sum (Fin r) Unit _ _]
      simp
    apply reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length M e
    exact exists_list_transvec_mul_mul_list_transvec_eq_diagonal_induction_length
      (fun N => IH (Fin r) N (by simp)) _

variable {n : Type*} [Fintype n] [DecidableEq n]

-- `Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal`, with lengths.
private theorem exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length
    (M : Matrix n n 𝕜) :
    ∃ (L L' : List (TransvectionStruct n 𝕜)) (D : n → 𝕜),
      L.length + L'.length ≤ Fintype.card n ^ 2 ∧
        (L.map toMatrix).prod * M * (L'.map toMatrix).prod = diagonal D := by
  have e : n ≃ Fin (Fintype.card n) := Fintype.equivOfCardEq (by simp)
  apply reindex_exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length M e
  simpa using exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length_aux
    (Fin (Fintype.card n)) (reindexAlgEquiv 𝕜 𝕜 e M)

/-- **Every square matrix over a field is `L · D · L'` with at most `N²` transvections.** Let `𝕜` be
a field and `n` a finite type of cardinality `N`. Every matrix `M : Matrix n n 𝕜` is a product
`M = t₁ ⋯ tₖ * diagonal D * t'₁ ⋯ t'ₗ`, where `D : n → 𝕜` gives a diagonal matrix and each
`tᵢ` and `t'ⱼ` is a transvection, the identity matrix plus one entry `c ∈ 𝕜` at an off-diagonal
position, with at most `N²` transvections in all: `k + l ≤ N²`.

Source: derived here, by counting the transvections in the proof of Mathlib's
`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, which states the factorization
without a count.
-/
theorem exists_list_transvec_mul_diagonal_mul_list_transvec_length_le (M : Matrix n n 𝕜) :
    ∃ (L L' : List (TransvectionStruct n 𝕜)) (D : n → 𝕜),
      M = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod ∧
        L.length + L'.length ≤ Fintype.card n ^ 2 := by
  obtain ⟨L, L', D, hlen, h⟩ := exists_list_transvec_mul_mul_list_transvec_eq_diagonal_length M
  refine ⟨L.reverse.map TransvectionStruct.inv, L'.reverse.map TransvectionStruct.inv, D, ?_,
    by simpa using hlen⟩
  suffices
    M =
      (L.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod * (L.map toMatrix).prod * M *
        ((L'.map toMatrix).prod * (L'.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod)
    by simpa [← h, Matrix.mul_assoc]
  rw [reverse_inv_prod_mul_prod, prod_mul_reverse_inv_prod, Matrix.one_mul, Matrix.mul_one]

/-- **Invertible matrices over `𝔽₂` are products of at most `N²` transvections.** Let `n` be a
finite type of cardinality `N`. Every matrix `M : Matrix n n (ZMod 2)` with `det M ≠ 0` is a
product of at most `N²` transvections, each the identity matrix plus one entry `c ∈ 𝔽₂` at an
off-diagonal position. For `c = 1` and the position `(i, j)`, it maps the column vector `x` to the
vector `x'` with `x'ᵢ = xᵢ + xⱼ` and `x'ₘ = xₘ` for `m ≠ i`: a controlled-NOT gate with control bit
`j` and target bit `i`.

Source: derived here from `exists_list_transvec_mul_diagonal_mul_list_transvec_length_le`: the
diagonal factor has determinant `det M`, which is nonzero, so each of its diagonal entries is `1`.
-/
theorem exists_list_transvec_prod_eq_length_le_of_det_ne_zero (M : Matrix n n (ZMod 2))
    (hM : M.det ≠ 0) :
    ∃ L : List (TransvectionStruct n (ZMod 2)),
      M = (L.map toMatrix).prod ∧ L.length ≤ Fintype.card n ^ 2 := by
  obtain ⟨L, L', D, hMD, hlen⟩ := exists_list_transvec_mul_diagonal_mul_list_transvec_length_le M
  have hprod : ∏ i, D i ≠ 0 := by
    rwa [hMD, det_mul, det_mul, det_toMatrix_prod, det_toMatrix_prod, det_diagonal, one_mul,
      mul_one] at hM
  have hD : D = fun _ => 1 := by
    funext i
    have hi : D i ≠ 0 := fun h => hprod (Finset.prod_eq_zero (Finset.mem_univ i) h)
    revert hi
    generalize D i = x
    revert x
    decide
  refine ⟨L ++ L', ?_, by simpa using hlen⟩
  rw [hMD, hD, diagonal_one, Matrix.mul_one, List.map_append, List.prod_append]

end MathlibExt.LinearAlgebra.Matrix.TransvectionLength
