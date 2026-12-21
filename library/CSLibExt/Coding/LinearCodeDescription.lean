/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Lossless matrix descriptions of linear codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.3, p. 38, states storage of $\min(nk,n(n-k))$ field symbols for a
finite-field linear code; lossless matrix descriptions over arbitrary fields and the finite
counting consequence are proved here. -/

namespace Cslib.CodingTheory.LinearCode

open Module Matrix

variable {F : Type*} [Field F] {n k : ℕ}

private theorem exists_generator_matrix (C : LinearCode F (Fin n)) (h : finrank F C = k) :
    ∃ G : Matrix (Fin k) (Fin n) F, ofGenerator G = C := by
  let b := finBasisOfFinrankEq F C h
  refine ⟨Matrix.of fun i ↦ (b i : Fin n → F), ?_⟩
  rw [ofGenerator, range_vecMulLinear]
  change Submodule.span F (Set.range (C.subtype ∘ b)) = C
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem exists_check_matrix (C : LinearCode F (Fin n)) (h : finrank F C = k) :
    ∃ H : Matrix (Fin (n - k)) (Fin n) F, ofParityCheck H = C := by
  have hd := finrank_add_finrank_dual C
  rw [h, Fintype.card_fin] at hd
  obtain ⟨H, hH⟩ := exists_generator_matrix (dual C) (show finrank F (dual C) = n - k by omega)
  exact ⟨H, by rw [← dual_ofGenerator, hH, dual_dual]⟩

/-- **Generator or check description.** For a length-$n$, dimension-$k$ linear code over a
field $F$, choose a generator matrix if $k≤\max(0,n-k)$, and a parity-check matrix otherwise.
The tag identifies which interpretation is used; it is fixed before looking at any codeword.
There are $n$ columns and respectively $k$ or $\max(0,n-k)$ rows.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.3, p. 38, states storage of $\min(nk,n(n-k))$ field symbols for a
finite-field linear code; the choice between a generator and a check matrix over any field is
defined here. -/
public noncomputable def compactMatrixDescription (C : LinearCode F (Fin n))
    (h : finrank F C = k) : Matrix (Fin k) (Fin n) F ⊕ Matrix (Fin (n - k)) (Fin n) F :=
  if k ≤ n - k then .inl (exists_generator_matrix C h).choose
  else .inr (exists_check_matrix C h).choose

/-- **Lossless description with the smaller entry count.** For a length-$n$, dimension-$k$
linear code $C$ over a field $F$, reading the generator tag by row span and the check tag by
kernel recovers $C$ exactly. The chosen matrix stores $\min(nk,n\max(0,n-k))$ field entries,
with the choice of tag determined by $n,k$ alone.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.3, p. 38, states storage of $\min(nk,n(n-k))$ field symbols for a
finite-field linear code; the row-span/kernel readback over arbitrary fields is proved here. -/
public theorem compactMatrixDescription_spec (C : LinearCode F (Fin n)) (h : finrank F C = k) :
    let d := compactMatrixDescription C h
    d.elim ofGenerator ofParityCheck = C ∧
      d.elim (fun _ ↦ Fintype.card (Fin k × Fin n)) (fun _ ↦ Fintype.card (Fin (n - k) × Fin n)) =
        min (n * k) (n * (n - k)) ∧ d.isLeft = decide (k ≤ n - k) := by
  dsimp only
  by_cases hk : k ≤ n - k
  · simp only [compactMatrixDescription, ite_eq_left hk, Sum.elim_inl, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_min_mul_left, min_eq_left hk]
    exact ⟨(exists_generator_matrix C h).choose_spec, Nat.mul_comm .., by simp [hk]⟩
  · simp only [compactMatrixDescription, ite_eq_right hk, Sum.elim_inr, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_min_mul_left, min_eq_right (le_of_not_ge hk)]
    exact ⟨(exists_check_matrix C h).choose_spec, Nat.mul_comm .., by simp [hk]⟩

private lemma count_described {D : Type*} [Finite D] (decode : D → LinearCode F (Fin n))
    (surj : ∀ C : {C : LinearCode F (Fin n) // finrank F C = k}, ∃ d, decode d = C.val) :
    Nat.card {C : LinearCode F (Fin n) // finrank F C = k} ≤ Nat.card D := by
  choose store restore using surj
  exact Nat.card_le_card_of_injective store fun C C' he ↦ Subtype.ext <|
    (restore C).symm.trans ((congrArg decode he).trans (restore C'))

/-- **Counting linear codes by matrix descriptions.** For a finite field $F$ of size $q$ and
natural numbers $n,k$, the number of dimension-$k$ subspaces of $F^n$ is at most
$q^{\min(nk,n\max(0,n-k))}$. Fixing $n,k$ fixes the tag, so there is no factor of two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.3, Proposition 2.3.3, p. 38, states storage of $\min(nk,n(n-k))$ field symbols for a
finite-field linear code; the bound on the number of subspaces over a finite field is deduced
here. -/
public theorem card_fixedDimension_le_pow_description [Finite F] (n k : ℕ) :
    Nat.card {C : LinearCode F (Fin n) // finrank F C = k} ≤
      Nat.card F ^ min (n * k) (n * (n - k)) := by
  have hcard (r : ℕ) : Nat.card (Matrix (Fin r) (Fin n) F) = Nat.card F ^ (n * r) := by
    rw [← Nat.card_congr Matrix.of, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, pow_mul]
  rw [Nat.mul_min_mul_left]
  rcases le_total k (n - k) with hk | hk
  · rw [min_eq_left hk, ← hcard]
    exact count_described ofGenerator fun C ↦ exists_generator_matrix C.val C.property
  · rw [min_eq_right hk, ← hcard]
    exact count_described ofParityCheck fun C ↦ exists_check_matrix C.val C.property

end Cslib.CodingTheory.LinearCode
