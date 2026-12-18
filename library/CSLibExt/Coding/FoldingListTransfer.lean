/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldedReedSolomon
public import MathlibExt.Combinatorics.Coding.ListDecoding

/-!
# List decoding after folding consecutive symbols

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.1.1, Claim 17.1.2 and Algorithm 17.1.1, p. 347; The claim transfers an RS relative decoding
radius to its folded code, and the algorithm unfolds before calling the RS decoder. Here the
list-size comparison applies to arbitrary finite codes, and a block-distance filter yields an
exact polynomial list for folded RS. -/

public section

namespace Cslib.CodingTheory.FoldedReedSolomon

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

variable {F : Type*} [Field F] [DecidableEq F] {N m : ℕ}

/-- **Cost of unfolding a disagreement.** Partition two words over a field $F$ with decidable
equality into $N$ consecutive blocks of $m$ symbols. If the folded words differ on $b$ blocks,
the original words differ on at most $mb$ scalar positions. Hamming distance counts positions
where the corresponding symbols, or blocks, are unequal.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.1.1, Claim 17.1.2 and Algorithm 17.1.1, p. 347; The claim's proof bounds the scalar errors
introduced by unfolding an erroneous RS block. Here for arbitrary words the scalar Hamming
distance is at most the block width times the number of disagreeing blocks. -/
theorem hammingDist_le_mul_fold (x y : Fin (N * m) → F) :
    hammingDist x y ≤ m * hammingDist (foldWord x) (foldWord y) := by
  classical
  let B := univ.filter fun i : Fin N ↦ foldWord x i ≠ foldWord y i
  change (univ.filter fun t ↦ x t ≠ y t).card ≤ m * B.card
  calc _ ≤ (B ×ˢ (univ : Finset (Fin m))).card := by
         apply card_le_card_of_injOn finProdFinEquiv.symm _ finProdFinEquiv.symm.injective.injOn
         intro t ht
         refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
         intro h
         have he := congrFun h (finProdFinEquiv.symm t).2
         change x (finProdFinEquiv (finProdFinEquiv.symm t)) =
           y (finProdFinEquiv (finProdFinEquiv.symm t)) at he
         exact (mem_filter.mp ht).2 (by simpa only [Equiv.apply_symm_apply] using he)
       _ = _ := by simp [Nat.mul_comm]

/-- **List sizes do not grow under folding.** Let $C$ be a finite set of length-$Nm$ words
over a field with decidable equality. Suppose each scalar word has at most $L$ codewords of
$C$ within $me$ Hamming disagreements. After grouping consecutive symbols into blocks of width
$m$, every received word of $N$ blocks has at most $L$ folded codewords within $e$ block
disagreements. For positive $m,N$ these two radii have the same relative size.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.1.1, Claim 17.1.2, p. 347; the book gives a radius transfer for folded RS. Here any finite
scalar code with lists of size at most L at radius me keeps the same cap at folded radius e,
without assuming linearity. -/
theorem isListDecodable_fold {C : Finset (Fin (N * m) → F)} {e L : ℕ}
    (hC : IsListDecodable C (m * e) L) : IsListDecodable (C.image foldWord) e L := by
  classical
  intro y
  let z := (foldWord (F := F) (n := N) (s := m)).symm y
  have hz : foldWord z = y := LinearEquiv.apply_symm_apply _ _
  rw [filter_image, card_image_of_injective _ foldWord.injective]
  apply le_trans _ (hC z)
  apply card_le_card; intro x hx
  obtain ⟨hxc, hxy⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxc, (hammingDist_le_mul_fold z x).trans
    (Nat.mul_le_mul_left _ (by simpa only [hz] using hxy))⟩

open scoped Classical in
/-- **Folded Reed–Solomon list bound.** For a finite field $F$ with decidable equality, fix
$N$ nonzero block starts, a nonzero multiplier $\gamma$, and natural numbers $m,k,e,L$.
The scalar code evaluates the polynomials of degree below $k$ on the $Nm$ positions obtained
by multiplying each start by $1,\gamma,\ldots,\gamma^{m-1}$. If every scalar ball of radius
$me$ contains at most $L$ codewords, every radius-$e$ ball in the folded code contains at
most $L$ block words. No distinctness of the evaluation nodes is needed for this implication.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.1.1, Claim 17.1.2, p. 347; the book folds geometrically ordered nonzero RS evaluation
points. Here the implication from a scalar list cap to a block list cap allows arbitrary nonzero
block starts and does not require distinct nodes. -/
theorem isListDecodable_foldedRS [Fintype F] (γ : Fˣ) (α : Fin N → Fˣ) (k e L : ℕ)
    (h : IsListDecodable (univ.filter (fun w : Fin (N * m) → F ↦
      w ∈ ReedSolomon.code (foldedPoints γ α) k)) (m * e) L) :
    IsListDecodable (univ.filter (fun w : Fin N → Fin m → F ↦
      w ∈ foldedLinearCode γ α m k)) e L := by
  classical
  convert isListDecodable_fold h using 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_image, foldedLinearCode, Submodule.mem_map,
    LinearEquiv.coe_coe]

/-- **Polynomial list decoder by unfolding.** Over a field $F$ with decidable equality,
choose $N$ nonzero block starts, a nonzero multiplier $\gamma$, a block width $m$, and
natural numbers $k,e,L$. For every received scalar word, suppose a decoder returns at most
$L$ polynomials and includes every polynomial of degree below $k$ whose evaluation word is
within $me$ scalar disagreements. For any received array of $N$ blocks, unfold it and call
this scalar decoder. Retaining just the polynomials of degree below $k$ within $e$ block
disagreements yields exactly the folded list and still uses at most $L$ entries. A block is
in disagreement if any one of its symbols differs.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.1.1, Claim 17.1.2 and Algorithm 17.1.1, p. 347; The book's algorithm returns the scalar
decoder's output after unfolding. Here an explicit degree and block-distance filter removes any
extra oracle answers, so the returned polynomials are exactly those within the folded radius,
still subject to the original list cap. -/
theorem polynomial_list_via_unfold (γ : Fˣ) (α : Fin N → Fˣ) (k e L : ℕ)
    (A : (Fin (N * m) → F) → Finset (Polynomial F)) (hL : ∀ z, (A z).card ≤ L)
    (hA : ∀ z p, p.degree < (k : WithBot ℕ) →
      hammingDist z (ReedSolomon.encode (foldedPoints γ α) p) ≤ m * e → p ∈ A z)
    (y : Fin N → Fin m → F) :
    let z := foldWord.symm y
    let D := (A z).filter fun p ↦
      p.degree < (k : WithBot ℕ) ∧ hammingDist y (foldedEncode γ α p) ≤ e
    D.card ≤ L ∧ ∀ p, p ∈ D ↔
      p.degree < (k : WithBot ℕ) ∧ hammingDist y (foldedEncode γ α p) ≤ e := by
  intro z D
  refine ⟨(card_le_card (filter_subset _ _)).trans (hL z), ?_⟩
  intro p
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun hp ↦ mem_filter.mpr ⟨hA z p hp.1 ?_, hp⟩⟩
  have h := hammingDist_le_mul_fold z (ReedSolomon.encode (foldedPoints γ α) p)
  rw [show foldWord z = y from foldWord.apply_symm_apply y] at h
  exact h.trans (Nat.mul_le_mul_left _ hp.2)

end Cslib.CodingTheory.FoldedReedSolomon
