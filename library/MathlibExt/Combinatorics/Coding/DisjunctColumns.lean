/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Disjunct columns from bounded intersections

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3.1, Definition 22.3.3, p. 418, gives the finite-matrix
disjunctness condition. Lemma 22.4.1, pp. 420–421, gives the quotient bound for positive
overlap bound, and §22.4.1, p. 421, uses a one-hot inner code with a Reed–Solomon outer code.
Here the product condition also treats zero overlap, and the distance criterion is proved for
arbitrary indexed codebooks.
-/

public section

namespace MathlibExt.Combinatorics.Coding.DisjunctColumns

open Finset

variable {I J A : Type*}

/-- **Disjunct columns.** A binary test matrix is $d$-disjunct if each column outside a
set of at most $d$ columns has a positive row absent from every column in the set.
Columns are represented by their sets of positive rows.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.3, Definition 22.3.3, p. 418. -/
@[expose] def IsDisjunct (cols : J → Finset I) (d : ℕ) : Prop :=
  ∀ S : Finset J, S.card ≤ d → ∀ j ∉ S, ∃ i ∈ cols j, ∀ k ∈ S, i ∉ cols k

/-- **Disjunctness from column intersections.** Columns containing at least $w$ rows,
with pairwise intersections of size at most $a$, are $d$-disjunct whenever $da<w$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.4, Lemma 22.4.1, pp. 420–421, for the integer quotient
$\lfloor(w-1)/a\rfloor$ when $a>0$; the product form also covers disjoint columns. -/
theorem isDisjunct_of_inter_card_le [DecidableEq I] (cols : J → Finset I) {d a w : ℕ}
    (hw : ∀ j, w ≤ (cols j).card) (ha : ∀ j k, j ≠ k → (cols j ∩ cols k).card ≤ a)
    (hd : d * a < w) : IsDisjunct cols d := by
  classical
  intro S hS j hj
  by_contra! h
  have hsub : cols j ⊆ S.biUnion (fun k ↦ cols j ∩ cols k) := by
    intro i hi
    obtain ⟨k, hk, hik⟩ := h i hi
    exact mem_biUnion.mpr ⟨k, hk, mem_inter.mpr ⟨hi, hik⟩⟩
  have hle := card_biUnion_le_card_mul S (fun k ↦ cols j ∩ cols k) a
    fun k hk ↦ ha j k (fun he ↦ hj (he ▸ hk))
  exact hd.not_ge (((hw j).trans (card_le_card hsub)).trans (hle.trans (Nat.mul_le_mul_right _ hS)))

/-- **Disjunctness of the one-hot expansion of a code.** Label a test row by a position
and an alphabet symbol. A word belongs to the row exactly when its symbol there matches.
For words of length $n$ separated by at least $D$, the test matrix is $d$-disjunct
whenever $d(n-D)<n$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.4, Lemma 22.4.1, pp. 420–421, and §22.4.1, p. 421, for the
one-hot expansion of a Reed–Solomon code; the criterion here permits any codebook. -/
theorem isDisjunct_code_graphs [Fintype I] [DecidableEq I] [DecidableEq A]
    (C : J → I → A) {D d : ℕ} (hsep : ∀ j k, j ≠ k → D ≤ hammingDist (C j) (C k))
    (hd : d * (Fintype.card I - D) < Fintype.card I) :
    IsDisjunct (fun j ↦ univ.image (fun i ↦ (i, C j i))) d := by
  classical
  let f j (i : I) := (i, C j i)
  have hinj j : Function.Injective (f j) := fun _ _ h ↦ congrArg Prod.fst h
  apply isDisjunct_of_inter_card_le _ (w := Fintype.card I) (a := Fintype.card I - D) _ _ hd
  · intro j; simp [f, card_image_of_injective _ (hinj j)]
  · intro j k hjk
    have agree : (univ.image (f j)) ∩ (univ.image (f k)) =
        (univ.filter fun i ↦ C j i = C k i).image (f j) := by
      ext z
      rcases z with ⟨i, x⟩
      simp [f, and_comm, and_assoc, eq_comm]
      grind
    change ((univ.image (f j)) ∩ (univ.image (f k))).card ≤ _
    rw [agree, card_image_of_injective _ (hinj j)]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i ↦ C j i = C k i)
    have hmin := hsep j k hjk
    rw [hammingDist] at hmin
    rw [card_univ] at hc
    have hh : D ≤ #{i | ¬ C j i = C k i} := by simpa only [ne_eq] using hmin
    exact Nat.le_sub_of_add_le <| (Nat.add_le_add_left hh _).trans hc.le

end MathlibExt.Combinatorics.Coding.DisjunctColumns
