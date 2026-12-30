/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import MathlibExt.LinearAlgebra.Matrix.RankManifold

/-!
# Block rank in the multiplicative von Staudt construction

For $c \times c$ matrices $A$, $B$, $C$ over a field, the $3c \times 3c$ block matrix with block
rows $(-I, 0, C)$, $(A, -I, 0)$ and $(0, B, -I)$ has rank $2c + \operatorname{rank}(BAC - I)$,
so its rank is $2c$ exactly when $BAC = I$ (`Matrix.rank_vonStaudtBlock`).
-/

namespace Matrix

variable {F : Type*} [Field F] {c : ℕ}

/-- **Block rank in the multiplicative von Staudt construction.** Let $F$ be a field, let $c$ be
a natural number, possibly $0$, and let $A$, $B$, $C$ be $c \times c$ matrices over $F$. Write
$I$ for the $c \times c$ identity matrix and let $M$ be the $3c \times 3c$ matrix over $F$ made of
the $c \times c$ blocks

$$M = \begin{pmatrix} -I & 0 & C \\ A & -I & 0 \\ 0 & B & -I \end{pmatrix}.$$

Then $\operatorname{rank} M = 2c + \operatorname{rank}(BAC - I)$. Consequently the three block
columns of $M$ span a space of dimension $2c$ exactly when $BAC = I$.

Source: Derived here from the
[Block rank in the multiplicative von Staudt construction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Combinatorics/matroid-theory/representability-of-matroids/multiplicative-von-staudt-block-rank.md),
which credits L. Kühne and G. Yashfe, *Representability of matroids by $c$-arrangements is
undecidable*, *Israel Journal of Mathematics* 252 (2022), 95–147; arXiv:1912.06123v2
(Lemma 3.6(b)) (not read; unverified) -/
public theorem rank_vonStaudtBlock (A B C : Matrix (Fin c) (Fin c) F) :
    (comp (Fin 3) (Fin 3) (Fin c) (Fin c) F !![-1, 0, C; A, -1, 0; 0, B, -1]).rank =
        2 * c + (B * A * C - 1).rank ∧
      ((comp (Fin 3) (Fin 3) (Fin c) (Fin c) F !![-1, 0, C; A, -1, 0; 0, B, -1]).rank = 2 * c ↔
        B * A * C = 1) := by
  classical
  set M := comp (Fin 3) (Fin 3) (Fin c) (Fin c) F !![-1, 0, C; A, -1, 0; 0, B, -1]
  -- Split the rows and columns as the first block against the last two.
  let f : Fin c ⊕ (Fin c ⊕ Fin c) → Fin 3 × Fin c :=
    Sum.elim (fun i ↦ (0, i)) (Sum.elim (fun i ↦ (1, i)) (fun i ↦ (2, i)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring⟩
    rintro (i | i | i) (j | j | j) h <;> simp_all [f, Prod.ext_iff]
  let e : Fin c ⊕ (Fin c ⊕ Fin c) ≃ Fin 3 × Fin c := Equiv.ofBijective f hf
  have hblocks : M.submatrix e e =
      fromBlocks (-1) (fromCols 0 C) (fromRows A 0) (fromBlocks (-1) 0 B (-1)) := by
    ext (i | i | i) (j | j | j) <;>
      simp [M, e, f, comp_apply, fromBlocks, fromRows_apply_inl, fromRows_apply_inr,
        fromCols_apply_inl, fromCols_apply_inr]
  have hinv : (-1 : Matrix (Fin c) (Fin c) F)⁻¹ = -1 :=
    inv_eq_left_inv (by rw [neg_one_mul, neg_neg])
  have hdet : IsUnit (-1 : Matrix (Fin c) (Fin c) F).det := by
    rw [det_neg, det_one, mul_one, Fintype.card_fin]
    exact (isUnit_one.neg).pow c
  -- Main's Schur rank formula `rank_fromBlocks_of_isUnit_det`, twice, at the top-left `-I`.
  have h₁ : fromBlocks (-1) 0 B (-1) - fromRows A (0 : Matrix (Fin c) (Fin c) F) *
      (-1 : Matrix (Fin c) (Fin c) F) * fromCols (0 : Matrix (Fin c) (Fin c) F) C =
      fromBlocks (-1) (A * C) B (-1) := by
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, fromRows_mul_fromCols, sub_neg_eq_add,
      fromBlocks_add]
    simp
  have h₂ : (-1 : Matrix (Fin c) (Fin c) F) - B * (-1) * (A * C) = B * A * C - 1 := by
    simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
    abel
  have hrank : M.rank = 2 * c + (B * A * C - 1).rank := by
    rw [← rank_submatrix M e e, hblocks, rank_fromBlocks_of_isUnit_det _ _ _ _ hdet, hinv, h₁,
      rank_fromBlocks_of_isUnit_det _ _ _ _ hdet, hinv, h₂, Fintype.card_fin]
    ring
  refine ⟨hrank, ?_⟩
  rw [hrank, add_eq_left, rank_eq_zero_iff, sub_eq_zero]

end Matrix
