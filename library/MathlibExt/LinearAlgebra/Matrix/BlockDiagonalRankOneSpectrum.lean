/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma

/-!
# A rank-one update of a block diagonal matrix

The change in the characteristic polynomial under a rank-one update is additive in the left
vector when the right vector is fixed. For a block diagonal base, splitting that vector at
the block boundary gives one block upper triangular update and one block lower triangular update.
The resulting polynomial identity determines which original eigenvalues survive in the full matrix.
-/

namespace Matrix

open Polynomial

section

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private theorem charmatrix_add_vecMulVec (A : Matrix ι ι R) (u y : ι → R) :
    (A + vecMulVec u y).charmatrix =
      A.charmatrix + vecMulVec (fun i ↦ -C (u i)) (fun j ↦ C (y j)) := by
  apply Matrix.ext
  intro i j
  simp only [charmatrix_apply, Matrix.add_apply, vecMulVec_apply, map_add, map_mul, neg_mul,
    ← sub_eq_add_neg, sub_sub]

/- With a common right vector, the two changes in characteristic polynomial add. -/
private theorem charpoly_add_vecMulVec_split (A : Matrix ι ι R) (u v y : ι → R) :
    (A + vecMulVec (u + v) y).charpoly =
      (A + vecMulVec u y).charpoly + (A + vecMulVec v y).charpoly - A.charpoly := by
  have hsplit : (fun i ↦ -C ((u + v) i)) = (fun i ↦ -C (u i)) + (fun i ↦ -C (v i)) := by
    funext i
    simp [add_comm]
  simp only [charpoly, charmatrix_add_vecMulVec, det_add_vecMulVec, hsplit, mulVec_add,
    dotProduct_add, eq_sub_iff_add_eq]
  ac_rfl

end

/-- **Characteristic polynomial of a rank-one update of a block diagonal matrix.**

Let $A_1,A_2$ be finite square matrices over a commutative ring. Split column vectors $x,y$
according to these two blocks, and set $B=(A_1\oplus A_2)+xy^{\mathsf T}$, with diagonal
blocks $B_{ii}=A_i+x_i y_i^{\mathsf T}$. Then
$\chi_B=\chi_{B_{11}}\chi_{A_2}+\chi_{A_1}\chi_{B_{22}}-\chi_{A_1}\chi_{A_2}$.
All characteristic polynomials use $\chi_M(X)=\det(XI-M)$, and the transpose in the update
does not conjugate its entries. Neither the blocks nor the update need be invertible.

Source: K. Castillo and I. Zaballa, *On a formula of Thompson and McEnteggert for the adjugate
matrix*, Linear Algebra and its Applications 634 (2022), 37–56,
[DOI](https://doi.org/10.1016/j.laa.2021.10.021), read in
[arXiv:2103.13739v1, Proposition 3.5, pp. 14–15](https://arxiv.org/pdf/2103.13739v1#page=14).
The proposition concerns spectral intersections over a field. The polynomial identity over a
commutative ring, including empty blocks, is derived here. -/
public theorem charpoly_fromBlocks_add_vecMulVec
    {R i j : Type*} [CommRing R] [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    (A₁ : Matrix i i R) (A₂ : Matrix j j R) (x y : i ⊕ j → R) :
    (fromBlocks A₁ 0 0 A₂ + vecMulVec x y).charpoly =
      (A₁ + vecMulVec (x ∘ Sum.inl) (y ∘ Sum.inl)).charpoly * A₂.charpoly +
        A₁.charpoly * (A₂ + vecMulVec (x ∘ Sum.inr) (y ∘ Sum.inr)).charpoly -
        A₁.charpoly * A₂.charpoly := by
  let A := fromBlocks A₁ 0 0 A₂
  let u : i ⊕ j → R := Sum.elim (x ∘ Sum.inl) 0
  let v : i ⊕ j → R := Sum.elim 0 (x ∘ Sum.inr)
  have huv : u + v = x := by
    funext p
    cases p <;> simp [u, v]
  have hu : A + vecMulVec u y = fromBlocks
      (A₁ + vecMulVec (x ∘ Sum.inl) (y ∘ Sum.inl))
      (vecMulVec (x ∘ Sum.inl) (y ∘ Sum.inr)) 0 A₂ := by
    ext (p | p) (q | q) : 2 <;> simp [A, u, vecMulVec_apply]
  have hv : A + vecMulVec v y = fromBlocks A₁ 0
      (vecMulVec (x ∘ Sum.inr) (y ∘ Sum.inl))
      (A₂ + vecMulVec (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
    ext (p | p) (q | q) : 2 <;> simp [A, v, vecMulVec_apply]
  have h : (A + vecMulVec x y).charpoly =
      (A + vecMulVec u y).charpoly + (A + vecMulVec v y).charpoly - A.charpoly := by
    simpa only [huv] using charpoly_add_vecMulVec_split A u v y
  simpa only [hu, hv, A, charpoly_fromBlocks_zero₂₁, charpoly_fromBlocks_zero₁₂] using h

section

variable {F : Type*} [CommRing F] {L : Type*} [Field L] [Algebra F L]
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

private theorem mem_spectrum_map_iff_aeval_charpoly (A : Matrix m m F) (z : L) :
    z ∈ spectrum L (A.map (algebraMap F L)) ↔ aeval z A.charpoly = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, IsRoot.def, eval_map_algebraMap]

/- If the block characteristic polynomial identity holds over the base ring, then over any
field of scalars where each original block's spectrum is disjoint from its updated spectrum,
intersecting either original spectrum with the full spectrum gives their common spectrum. -/
private theorem spectrum_inter_eq_of_block_charpoly (A₁ : Matrix m m F) (A₂ : Matrix n n F)
    (B₁₁ : Matrix m m F) (B₂₂ : Matrix n n F) (B : Matrix p p F)
    (hχ : B.charpoly = B₁₁.charpoly * A₂.charpoly + A₁.charpoly * B₂₂.charpoly -
      A₁.charpoly * A₂.charpoly)
    (h₁ : Disjoint (spectrum L (A₁.map (algebraMap F L)))
      (spectrum L (B₁₁.map (algebraMap F L))))
    (h₂ : Disjoint (spectrum L (A₂.map (algebraMap F L)))
      (spectrum L (B₂₂.map (algebraMap F L)))) :
    spectrum L (A₁.map (algebraMap F L)) ∩ spectrum L (A₂.map (algebraMap F L)) =
        spectrum L (B.map (algebraMap F L)) ∩ spectrum L (A₁.map (algebraMap F L)) ∧
      spectrum L (A₁.map (algebraMap F L)) ∩ spectrum L (A₂.map (algebraMap F L)) =
        spectrum L (B.map (algebraMap F L)) ∩ spectrum L (A₂.map (algebraMap F L)) := by
  simp only [Set.disjoint_left, mem_spectrum_map_iff_aeval_charpoly] at h₁ h₂
  constructor <;> ext z <;> simp only [Set.mem_inter_iff, mem_spectrum_map_iff_aeval_charpoly]
  · by_cases hz : aeval z A₁.charpoly = 0
    · simp [hχ, hz, h₁ hz]
    · simp [hz]
  · by_cases hz : aeval z A₂.charpoly = 0
    · simp [hχ, hz, h₂ hz]
    · simp [hz]

end

/-- **Eigenvalues retained from two blocks under a common rank-one update.**

Let $A_1,A_2$ be finite square matrices over a commutative ring $R$ mapping to a field $L$.
Form $B=(A_1\oplus A_2)+xy^{\mathsf T}$, and let $B_{11},B_{22}$ be its diagonal blocks.
Read all spectra in $L$ after applying the given scalar map. If $\sigma(A_i)$ and
$\sigma(B_{ii})$ are disjoint for each $i=1,2$, then
$\sigma(A_1)\cap\sigma(A_2)=\sigma(B)\cap\sigma(A_1)=\sigma(B)\cap\sigma(A_2)$.
This is an equality of sets of eigenvalues, not a multiplicity statement.

Source: K. Castillo and I. Zaballa, *On a formula of Thompson and McEnteggert for the adjugate
matrix*, Linear Algebra and its Applications 634 (2022), 37–56,
[DOI](https://doi.org/10.1016/j.laa.2021.10.021), read in
[arXiv:2103.13739v1, Proposition 3.5, pp. 14–15](https://arxiv.org/pdf/2103.13739v1#page=14).
The authors state the spectral equalities over a field assuming geometric multiplicity one for
the eigenvalues of both original blocks. The result here needs no separate multiplicity
hypothesis and allows scalar change from a commutative ring to a field. -/
public theorem spectrum_inter_fromBlocks_add_vecMulVec {R L i j : Type*} [CommRing R] [Field L]
    [Algebra R L] [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    (A₁ : Matrix i i R) (A₂ : Matrix j j R) (x y : i ⊕ j → R) :
    let B := fromBlocks A₁ 0 0 A₂ + vecMulVec x y
    let B₁₁ := A₁ + vecMulVec (x ∘ Sum.inl) (y ∘ Sum.inl)
    let B₂₂ := A₂ + vecMulVec (x ∘ Sum.inr) (y ∘ Sum.inr)
    let f := algebraMap R L
    Disjoint (spectrum L (A₁.map f)) (spectrum L (B₁₁.map f)) →
      Disjoint (spectrum L (A₂.map f)) (spectrum L (B₂₂.map f)) →
      spectrum L (A₁.map f) ∩ spectrum L (A₂.map f) =
          spectrum L (B.map f) ∩ spectrum L (A₁.map f) ∧
        spectrum L (A₁.map f) ∩ spectrum L (A₂.map f) =
          spectrum L (B.map f) ∩ spectrum L (A₂.map f) := by
  intro B B₁₁ B₂₂ f h₁ h₂
  exact spectrum_inter_eq_of_block_charpoly A₁ A₂ B₁₁ B₂₂ B
    (charpoly_fromBlocks_add_vecMulVec A₁ A₂ x y) h₁ h₂

end Matrix
