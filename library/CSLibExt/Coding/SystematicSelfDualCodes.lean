/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# The hull and self-duality of a systematic code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercises 2.30 and 2.33(1)–(2), p. 50, ask for a nontrivial
hull example, the dimension of a self-dual code, and binary repeated-block self-duality. The
systematic hull rank formula and the test $AA^{\mathsf T}=-I$ for a general systematic
generator are proved here.
-/

@[expose] public section
namespace Cslib.CodingTheory.SystematicSelfDual

open LinearCode Matrix Module
variable {F I J : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype J]

private lemma gram (A : Matrix I J F) :
    (fromCols (1 : Matrix I I F) A) * (fromCols (1 : Matrix I I F) A)ᵀ = 1 + A * Aᵀ := by
  rw [transpose_fromCols, fromCols_mul_fromRows]; simp

/-- **Dimension of a systematic code's hull.** Let $A$ have $k$ rows and finitely many columns
 over a field $F$. Give the row and parity blocks separate coordinates and let $C$ be the row
 space of $[I_k\mid A]$. The hull is the intersection of $C$ with its dot-product dual. Its
 dimension plus the rank of $I_k+AA^{\mathsf T}$ equals $k$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercises 2.30 and 2.33, p. 50 (nonzero intersection
and self-duality; the systematic hull formula is proved here). -/
theorem hull_dimension (A : Matrix I J F) :
    let C := ofGenerator (fromCols (1 : Matrix I I F) A)
    finrank F (C ⊓ dual C : LinearCode F (I ⊕ J)) + (1 + A * Aᵀ).rank = Fintype.card I := by
  classical
  let G := fromCols (1 : Matrix I I F) A
  let C := ofGenerator G
  let D := (1 + A * Aᵀ).mulVecLin.ker
  let E := G.vecMulLinear
  have inj : Function.Injective E := by
    intro x y he; funext i
    exact (encode_fromCols_one_inl A x i).symm.trans
      ((congrFun he (Sum.inl i)).trans (encode_fromCols_one_inl A y i))
  have hdual (x : I → F) : E x ∈ dual C ↔ x ∈ D := by
    rw [show dual C = ofParityCheck G from dual_ofGenerator G, mem_ofParityCheck]
    change G *ᵥ (x ᵥ* G) = 0 ↔ (1 + A * Aᵀ) *ᵥ x = 0
    rw [← mulVec_transpose, mulVec_mulVec, gram]
  have heq : D.map E = C ⊓ dual C := by
    ext v; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,rfl⟩, (hdual x).2 hx⟩
    · rintro ⟨⟨x,rfl⟩, hx⟩; exact ⟨x, (hdual x).1 hx, rfl⟩
  change finrank F ↥(C ⊓ dual C) + _ = _
  rw [← heq, ← (D.equivMapOfInjective E inj).finrank_eq]
  have hr := LinearMap.finrank_range_add_finrank_ker (1 + A * Aᵀ).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hr
  exact (Nat.add_comm ..).trans hr

/-- **Self-duality test for a systematic generator.** Over a field $F$, take a square matrix
 $A$ of finite order $k$ and generate a length-$2k$ code with the rows of $[I_k\mid A]$.
 This code equals its standard dot-product dual if and only if $AA^{\mathsf T}=-I_k$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.33(1)–(2), p. 50 (the source defines self-dual
codes and treats the binary code $\{(x,x)\}$; the criterion $AA^{\mathsf T}=-I_k$ for a
systematic generator over an arbitrary field is derived here). -/
theorem self_dual_iff (A : Matrix I I F) :
    let C := ofGenerator (fromCols (1 : Matrix I I F) A)
    C = dual C ↔ A * Aᵀ = -1 := by
  simp only [dual_ofGenerator, ofGenerator_eq_ofParityCheck_iff, gram, rank_fromCols_one,
    Fintype.card_sum, and_true]
  exact add_eq_zero_iff_eq_neg'.trans (by simp)

/-- **Length and dimension of a self-dual code.** If a linear code over any field equals its
 standard dot-product dual on a finite coordinate set, then its length is twice its dimension.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.33(1), p. 50 (the source states it for codes over
a finite field $\mathbb F_q$; Exercise 2.31 notes that dimension and duals carry over to
$\mathbb R$, and the proof of Lemma 2.2.8 counts dimensions by rank–nullity). -/
theorem length_eq_twice_dimension {ι : Type*} [Fintype ι] (C : LinearCode F ι)
    (hc : C = dual C) : Fintype.card ι = 2 * finrank F C := by
  have h := finrank_add_finrank_dual C
  rw [← hc, ← two_mul] at h; exact h.symm

/-- **Repeated-block codes in characteristic two.** Fix a characteristic-two field $F$ and a
 finite set $I$ of coordinates. The code generated by $[I\mid I]$ consists precisely of all
 pairs $(x,x)$ of $I$-indexed words, and it is its own dot-product dual.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.33(2), p. 50 (the source takes the binary field). -/
theorem repeated_blocks [CharP F 2] :
    let C := ofGenerator (fromCols (1 : Matrix I I F) 1)
    C = dual C ∧ ∀ v, v ∈ C ↔ ∀ i, v (Sum.inl i) = v (Sum.inr i) := by
  refine ⟨(self_dual_iff _).2 ?_, fun v ↦ ?_⟩
  · rw [transpose_one, mul_one]
    ext i j; exact (CharTwo.neg_eq ((1 : Matrix I I F) i j)).symm
  · constructor
    · rintro ⟨x,rfl⟩ i
      simp [vecMul_fromCols]
    · intro h
      refine ⟨fun i ↦ v (Sum.inl i), funext fun j ↦ ?_⟩
      cases j with
      | inl i => exact encode_fromCols_one_inl _ _ _
      | inr i => simpa [vecMul_fromCols, Matrix.vecMulLinear_apply] using h i

end Cslib.CodingTheory.SystematicSelfDual
