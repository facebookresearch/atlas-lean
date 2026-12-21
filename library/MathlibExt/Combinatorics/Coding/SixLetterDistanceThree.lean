/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import MathlibExt.Combinatorics.Coding.HammingSpherePacking
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Distance-three codes on a restricted alphabet

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.23, p. 49; The exercise asks for a good distance-three code on six symbols and
hints at a seven-ary Hamming code. Here syndrome classes of restricted words give a finite
family at projective lengths, together with a packing comparison rather than an optimality
claim. -/

@[expose] public section
namespace Cslib.CodingTheory.RestrictedHamming

open Finset
variable {A F V I : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype I]

/-- **Syndrome of a word on a smaller alphabet.** Embed the alphabet $A$ in a field $F$ by
$e$ and choose a column $v_i$ in an $F$-vector space for every position of a finite set $I$.
For a word $x$ the check value is $\sum_i e(x_i)v_i$. No addition on $A$ is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.23, p. 49; The hint suggests starting from seven-ary Hamming checks. Here the
syndrome of a word on a smaller alphabet is defined via an injective field labeling and a
weighted column sum; no field or group structure is required on the smaller alphabet. -/
def check (e : A ↪ F) (v : I → V) (x : I → A) : V := ∑ i, e (x i) • v i

/-- **Each syndrome class corrects one symbol error.** For a finite set of positions $I$,
embed a decidable alphabet $A$ in a field $F$. Let the check columns $v_i$ be nonzero in an
$F$-vector space, with every two different columns linearly independent. If distinct words
$x,y$ have equal check sums $\sum_i e(x_i)v_i=\sum_i e(y_i)v_i$, then they differ in at least
three coordinates. This applies also to a nonzero syndrome.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.23, p. 49; The exercise asks for a six-letter distance-three construction. Here
any injectively field-labeled alphabet and nonzero, pairwise independent check columns give
pairwise distance at least three within every syndrome class, including a nonzero class. -/
theorem separated [DecidableEq A] (e : A ↪ F) (v : I → V) (hn : ∀ i, v i ≠ 0)
    (hi : ∀ i j, i ≠ j → LinearIndependent F ![v i, v j]) {x y : I → A}
    (hne : x ≠ y) (h : check e v x = check e v y) : 3 ≤ hammingDist x y := by
  classical
  let S := univ.filter fun i ↦ x i ≠ y i
  let c (i : I) := e (x i) - e (y i)
  have hc (i) (hm : i ∈ S) : c i ≠ 0 := sub_ne_zero.mpr (e.injective.ne (mem_filter.mp hm).2)
  have he : ∑ i ∈ S, c i • v i = 0 := by
    rw [sum_subset (subset_univ S) (fun i _ hh ↦ by
      have hx : x i = y i := by simpa [S] using hh
      simp [c, hx])]
    simpa only [c, sub_smul, sum_sub_distrib, check] using sub_eq_zero.mpr h
  change 3 ≤ S.card
  have hpos : 0 < S.card := hammingDist_pos.mpr hne
  by_contra! small
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h₁ | h₂
  · obtain ⟨i, hs⟩ := card_eq_one.mp h₁
    have hnz := hc i (hs ▸ mem_singleton_self i)
    rw [hs, sum_singleton] at he
    exact (smul_ne_zero hnz (hn i)) he
  · obtain ⟨i, j, hij, hs⟩ := card_eq_two.mp h₂
    have hnz := hc i (hs ▸ mem_insert_self i {j})
    rw [hs, sum_pair hij] at he
    exact hnz ((LinearIndependent.pair_iff.mp (hi i j hij) _ _ he).1)

/-- **A large class of restricted Hamming words.** Suppose $A$ is a finite alphabet with
decidable equality, $e:A\hookrightarrow F$ labels it in a field, and the finite syndrome space
$V$ is a vector space over $F$. For finitely many positions $I$, let the columns $v_i$ in
$V$ be nonzero and pairwise linearly independent. Some syndrome class $C$ then satisfies
$|A|^{|I|}\le |V|\,|C|$ and has no two distinct words differing in fewer than three places.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.23, p. 49; The exercise suggests restricting a seven-ary Hamming construction.
Here averaging all words over the finite syndrome space V produces a class with at least
|A|^|I|/|V| words and pairwise distance at least three under the independent-column hypotheses.
-/
theorem large_class [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    (e : A ↪ F) (v : I → V) (hn : ∀ i, v i ≠ 0)
    (hi : ∀ i j, i ≠ j → LinearIndependent F ![v i, v j]) :
    ∃ z : V, let C := univ.filter fun x ↦ check e v x = z
      Fintype.card A ^ Fintype.card I ≤ Fintype.card V * C.card ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
  classical
  let size (z : V) := (univ.filter fun x ↦ check e v x = z).card
  obtain ⟨z, _, hz⟩ := exists_max_image (univ : Finset V) size univ_nonempty
  refine ⟨z, ?_, fun x hx y hy hxy ↦ separated e v hn hi hxy
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
  have hs := sum_card_fiberwise_eq_card_filter (univ : Finset (I → A)) (univ : Finset V) (check e v)
  have ht : ∑ z', size z' = Fintype.card A ^ Fintype.card I := by simpa [size] using hs
  rw [← ht]
  change (∑ z', size z') ≤ Fintype.card V * size z
  simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] using sum_le_sum hz

/-- **A six-letter distance-three family.** For every natural check dimension $h$ take
$N=(7^h-1)/6$ coordinates. There is a set $C$ of six-letter words with pairwise distance at
least three and $6^N\le(6N+1)|C|$. The one-error packing bound gives $(5N+1)|C|\le6^N$.
Thus the construction has at least $(5N+1)/(6N+1)$ times the size permitted by packing;
no linear structure on the six letters and no claim of optimality are required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.7, Exercise 2.23, p. 49; The exercise asks for the best six-letter family one can design,
without specifying exact sizes. Here six labels in the field of order seven give size at least
6^N/(6N+1) at N=(7^h−1)/6, while one-error sphere packing gives upper bound 6^N/(5N+1); equality
with the optimum is not asserted. -/
theorem six_letters (h : ℕ) : let N := (7 ^ h - 1) / 6
    ∃ C : Finset (Fin N → Fin 6), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) ∧
      6 ^ N ≤ (6 * N + 1) * C.card ∧ (5 * N + 1) * C.card ≤ 6 ^ N := by
  classical
  intro N
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let K := ZMod 7
  let V := Fin h → K
  let P := Projectivization K V
  let : Fintype P := Fintype.ofFinite P
  have hK : Nat.card K = 7 := Nat.card_zmod _
  have hV : Nat.card V = 7 ^ h := by rw [Nat.card_fun, Nat.card_fin, hK]
  have hc : Fintype.card P = N := by
    rw [Fintype.card_eq_nat_card, Projectivization.card'' K V, hV, hK]
  let b : Fin N ≃ P := (Fintype.equivFinOfCardEq hc).symm
  let e : Fin 6 ↪ K :=
    (Fin.castLEEmb (by decide : 6 ≤ 7)).trans (ZMod.finEquiv 7).toEquiv.toEmbedding
  obtain ⟨z, hs, hd⟩ := large_class e (fun i ↦ (b i).rep) (fun i ↦ (b i).rep_ne_zero)
    (fun i j hij ↦ Projectivization.linearIndependent_pair_iff_ne.mpr (b.injective.ne hij))
  let C := univ.filter fun x ↦ check e (fun i ↦ (b i).rep) x = z
  have hp : 7 ^ h = 6 * N + 1 := by
    have hP : Nat.card P = N := Fintype.card_eq_nat_card.symm.trans hc
    have hp := Projectivization.card' K V
    change Nat.card V = Nat.card P * (Nat.card K - 1) + 1 at hp
    simpa only [hV, hP, hK, Nat.reduceSub, Nat.mul_comm N] using hp
  refine ⟨C, hd, ?_, ?_⟩
  · simpa only [Fintype.card_fin, Fintype.card_eq_nat_card (α := V), hV, hp] using hs
  · have H := MathlibExt.Combinatorics.Coding.HammingSpherePacking.hamming_sphere_packing_bound
      (t := 1) C (by decide) hd
    simpa [sum_range_succ, Nat.mul_comm, Nat.add_comm, Nat.mul_left_comm] using H

end Cslib.CodingTheory.RestrictedHamming
