/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Hamming-list occupancies of a fixed finite code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, Lemma 8.1.2, pp. 161–162. The book gives a center meeting the mean for a fixed q-ary code
and radius at most the block length. The higher moments, equality criterion and arbitrary natural
radius extension are established here. This is not a random-code witness count.
-/

@[expose] public section
namespace MathlibExt.Coding.HammingListMoments
open Finset
variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

/-- **List at a center.** For a code on finite coordinates over a finite alphabet, keep
its distinct codewords at Hamming distance at most the natural radius $e$ from the center.
Boundary words are included, and no linear or distance hypothesis is imposed on the code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, Lemma 8.1.2, pp. 161–162, counts words in a closed Hamming ball; the finite-coordinate list
notation is defined here. -/
def members (C : Finset (I → F)) (y : I → F) (e : ℕ) : Finset (I → F) :=
  C.filter fun c ↦ hammingDist c y ≤ e

/-- **Centers covering all the words of a sublist.** Given a finite set of words over a
finite alphabet, take all centers whose radius-$e$ closed Hamming balls contain the set.
For the empty set this gives every center.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, proof of Lemma 8.1.2, pp. 161–162, uses the mean number of codewords in the closed ball
around a uniform center; the simultaneous covering set for an arbitrary sublist is defined here. -/
def covering (T : Finset (I → F)) (e : ℕ) : Finset (I → F) :=
  univ.filter fun y ↦ ∀ c ∈ T, hammingDist c y ≤ e

/-- **All binomial moments of a fixed code's list profile.**
For finite coordinate and alphabet types, a code, radius and
natural $k$, summing $\binom{L_y}{k}$ over centers gives the sum of common-ball intersection
sizes over all $k$-word sublists, where $L_y$ counts the codewords within the closed ball
at $y$. This is an identity for one fixed code; the centers, not the code, are averaged.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, Lemma 8.1.2, pp. 161–162, uses the first moment for a uniform center; the fixed-code
identity for every order $k$ is proved here. -/
theorem binomial_moments (C : Finset (I → F)) (e k : ℕ) :
    ∑ y : I → F, (members C y e).card.choose k = ∑ T ∈ C.powersetCard k, (covering T e).card := by
  classical
  have eqn (y : I → F) : (C.powersetCard k).filter (fun T ↦ ∀ c ∈ T, hammingDist c y ≤ e) =
      (members C y e).powersetCard k := by
    ext T; simp only [mem_filter, mem_powersetCard, members]
    constructor
    · rintro ⟨⟨hC, hcard⟩, hball⟩
      exact ⟨fun c hc ↦ mem_filter.mpr ⟨hC hc, hball c hc⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun c hc ↦ (mem_filter.mp (hsub hc)).1, hcard⟩,
        fun c hc ↦ (mem_filter.mp (hsub hc)).2⟩
  simp_rw [← card_powersetCard, ← eqn, card_filter]
  rw [sum_comm]; simp only [covering,card_filter]

/-- **First moment and a center with at least the average list size.** On $n$ coordinates
over a nonempty alphabet of size $q$, write $V_e$ for the common Hamming ball volume. The
sum of list sizes over all centers equals $|C|V_e$, and some center contains at least
$|C|V_e/q^n$ codewords. These statements also cover an empty code and the length-zero word.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, Lemma 8.1.2, pp. 161–162, states the dense-ball guarantee for $0\le e\le n$. The counting
form without division and unrestricted natural radius is proved here. -/
theorem dense_ball [Nonempty F] (C : Finset (I → F)) (e : ℕ) :
    let V := ∑ i ∈ range (e+1), (Fintype.card I).choose i * (Fintype.card F - 1)^i
    (∑ y, (members C y e).card) = C.card * V ∧
      ∃ y, C.card * V ≤ (Fintype.card F)^(Fintype.card I) * (members C y e).card := by
  classical
  intro V
  have H : ∑ y, (members C y e).card = C.card * V := by
    simp only [members,card_filter]; rw [sum_comm]
    have one (c : I → F) : (∑ y : I → F, if hammingDist c y ≤ e then 1 else 0) = V := by
      rw [← card_filter]; exact Hamming.card_ball c e
    simp_rw [one]; simp
  obtain ⟨y, _, hy⟩ :=
    exists_max_image (univ : Finset (I → F)) (fun z ↦ (members C z e).card) univ_nonempty
  refine ⟨H,y,?_⟩; rw [← H]
  simpa using sum_le_sum (s := (univ : Finset (I → F))) (fun z _ ↦ hy z (mem_univ _))

/-- **Intersection mass forces an oversized list.** For a finite coordinate set and finite alphabet,
if the sum of
squared list sizes exceeds $B$ times the sum of list sizes, then at least one center has
more than $B$ codewords. The square sum is exactly the sum of intersections over ordered
pairs of codewords, including the repeated-word pairs; no sampling independence is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, Lemma 8.1.2, pp. 161–162, uses the mean list size only; the ordered-pair intersection
identity and second-moment obstruction are proved here. -/
theorem pair_obstruction (C : Finset (I → F)) (e B : ℕ) :
    let P := ∑ c ∈ C, ∑ d ∈ C, (Hamming.ball c e ∩ Hamming.ball d e).card
    (∑ y, (members C y e).card^2) = P ∧
      (B * (∑ y, (members C y e).card) < P → ∃ y, B < (members C y e).card) := by
  classical
  intro P
  have hh (y : I → F) : (members C y e).card^2 = ∑ c ∈ C, ∑ d ∈ C,
      if hammingDist c y ≤ e ∧ hammingDist d y ≤ e then 1 else 0 := by
    rw [sq]; simp only [members,card_filter, sum_mul, mul_sum, ite_mul, one_mul, zero_mul]
    apply sum_congr rfl; intro c _; apply sum_congr rfl; intro d _; split <;> simp_all
  have eqn : (∑ y, (members C y e).card^2) = P := by
    simp_rw [hh]; rw [sum_comm]; apply sum_congr rfl; intro c _; rw [sum_comm]
    apply sum_congr rfl; intro d _; rw [← card_filter]; congr 1; ext y; simp [Hamming.mem_ball]
  refine ⟨eqn, ?_⟩; intro bad; by_contra! small
  have H := sum_le_sum (s := (univ : Finset (I → F))) fun y _ ↦
    Nat.mul_le_mul_left (members C y e).card (small y)
  simp only [← sq, ← sum_mul] at H
  rw [← eqn, Nat.mul_comm B] at bad
  omega


/-- **Equality in the pair-moment list bound.**
On a finite nonempty word space of fixed length, write $N$
for its size, $A$ for the sum over centers of the closed radius-$e$ list size of a fixed
code, and $P$ for the sum of intersection sizes over ordered pairs of its codewords.
Then $A^2\le NP$. Equality holds exactly when every center has the same list size. In
particular, if the covering multiplicity is not constant, pair intersections detect a
strict deviation from the average even when the first moment is integral.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§8.1, Lemma 8.1.2 and its proof, pp. 161–162, give the first moment for a uniform center; the
second-moment inequality and equality criterion are proved here. -/
theorem constant_iff [Nonempty F] (C : Finset (I → F)) (e : ℕ) :
    let A := ∑ y, (members C y e).card
    let P := ∑ c ∈ C, ∑ d ∈ C, (Hamming.ball c e ∩ Hamming.ball d e).card
    let N := Fintype.card (I → F)
    A^2 ≤ N*P ∧ (A^2 = N*P ↔ ∀ x y, (members C x e).card = (members C y e).card) := by
  intro A P N
  let f (y : I → F) := (members C y e).card
  have hP : ∑ y, (f y)^2 = P := (pair_obstruction C e 0).1
  have hA : ∑ y, f y = A := rfl
  have hN : 0 < N := Fintype.card_pos
  have iden : ∑ y, ((N : ℤ)*f y - A)^2 = (N : ℤ)*(N*P - (A:ℤ)^2) := by
    have g y : ((N : ℤ)*f y - A)^2 = (N:ℤ)^2*((f y : ℤ)^2) - (2*N*A)*f y + (A:ℤ)^2 := by ring
    simp_rw [g]; rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    simp only [← Nat.cast_pow, ← Nat.cast_sum, hP, hA, sum_const, card_univ, nsmul_eq_mul]
    dsimp only [N]; push_cast; ring
  have h₀ : 0 ≤ ∑ y, ((N : ℤ)*f y - A)^2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have HN : (0 : ℤ) < N := by exact_mod_cast hN
  have hle : (0 : ℤ) ≤ N*P - (A:ℤ)^2 := (mul_nonneg_iff_of_pos_left HN).mp (iden ▸ h₀)
  refine ⟨by exact_mod_cast (sub_nonneg.mp hle), ?_⟩
  constructor
  · intro he x y
    have he' : (A:ℤ)^2 = N*P := by exact_mod_cast he
    rw [he', sub_self,mul_zero] at iden
    have hh := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ sq_nonneg ((N:ℤ)*f y - A))).mp iden
    have hxx := hh x (mem_univ x); have hyy := hh y (mem_univ y)
    have eq : (N:ℤ)*f x = (N:ℤ)*f y := by
      simp only [sq_eq_zero_iff, sub_eq_zero] at hxx hyy
      exact hxx.trans hyy.symm
    exact_mod_cast mul_left_cancel₀ HN.ne' eq
  · intro same
    let x : I → F := fun _ ↦ Classical.choice ‹Nonempty F›
    have hf y : f y = f x := same y x
    have hs := hA; have hq := hP
    simp only [hf, sum_const, card_univ,nsmul_eq_mul,Nat.cast_id] at hs hq
    rw [← hs, ← hq]; change (N*f x)^2 = N*(N*f x^2); ring

end MathlibExt.Coding.HammingListMoments
