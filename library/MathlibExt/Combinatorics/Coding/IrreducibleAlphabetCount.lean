/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Counting monic irreducible polynomials of arbitrary degree over a finite field

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1, Theorem 5.1.9, p. 97, states the order of growth for prime
fields and notes the general finite-field case. Here explicit bounds on the remainder and the
constants in the count are proved for every finite field and degree at least two.
-/

public section

open Polynomial Finset

namespace FiniteField

private lemma small_degrees_sum {q s : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) :
    2 * (∑ j ∈ range (s / 2), q ^ (j + 1)) ≤ q ^ s := by
  by_cases he : s = 2
  · subst s
    simpa [pow_two] using Nat.mul_le_mul_right q hq
  have hgeo (h : ℕ) : (∑ j ∈ range h, q ^ (j + 1)) ≤ q ^ (h + 1) := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [sum_range_succ, pow_succ q (h + 1)]
      exact (Nat.add_le_add_right ih _).trans (by simpa [Nat.mul_two] using
        (Nat.mul_le_mul_left (q ^ (h + 1)) hq))
  calc 2 * _ ≤ q * q ^ (s / 2 + 1) := Nat.mul_le_mul hq (hgeo _)
       _ = q ^ (s / 2 + 2) := (pow_succ' ..).symm
       _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma half_of_proper_dvd {d s : ℕ} (hd : d ∣ s) (hne : d ≠ s) (hs : 0 < s) :
    d ≤ s / 2 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by rcases k with _ | _ | k <;> simp_all
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left d hk)

private lemma degree_fibers (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (s : ℕ) [NeZero s] :
    let L := Extension K p s
    let good := {x : L | (minpoly K x).natDegree = s}
    good.ncard = s * Set.ncard {f : K[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = s} := by
  classical
  intro L good
  let := Fintype.ofFinite L
  let μ := minpoly K (B := L)
  let A := good.toFinset
  have hint (x : L) : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have himage : (↑(A.image μ) : Set K[X]) = {f | f.Monic ∧ Irreducible f ∧ f.natDegree = s} := by
    ext f
    constructor
    · intro hf
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
      exact ⟨minpoly.monic (hint x), minpoly.irreducible (hint x), Set.mem_toFinset.mp hx⟩
    · rintro ⟨hm, hi, hd⟩
      have hdvd : f ∣ X ^ Nat.card K ^ s - X := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
        (by rw [hd])
      have hsplit := (IsSplittingField.splits L (X ^ Nat.card K ^ s - X : K[X])).of_dvd
        (map_ne_zero (X_pow_sub_X_ne_zero (Nat.one_lt_pow (NeZero.ne s) Finite.one_lt_card)))
        (map_dvd _ hdvd)
      obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero (fun hz ↦ by
        have h := natDegree_eq_of_degree_eq_some (n := 0) hz
        rw [natDegree_map, hd] at h
        exact NeZero.ne s h)
      have he := minpoly.eq_of_irreducible_of_monic hi (show aeval x f = 0 by
        rwa [aeval_def, ← eval_map]) hm
      refine mem_image.mpr ⟨x, Set.mem_toFinset.mpr ?_, he.symm⟩
      change (minpoly K x).natDegree = s
      rwa [← he]
  have hfiber (f : K[X]) (hf : f ∈ A.image μ) : (A.filter fun x ↦ μ x = f).card = s := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
    have hdeg : (μ x).natDegree = s := Set.mem_toFinset.mp hx
    have he : (A.filter fun y ↦ μ y = μ x) = ((μ x).rootSet L).toFinset := by
      ext y
      simp only [mem_filter, Set.mem_toFinset, mem_rootSet, A]
      constructor
      · rintro ⟨_, hy⟩
        rw [← hy]
        exact ⟨minpoly.ne_zero (hint y), minpoly.aeval K y⟩
      · rintro ⟨_, hy⟩
        have h := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hint x)) hy
          (minpoly.monic (hint x))
        change μ x = μ y at h
        exact ⟨show (μ y).natDegree = s from (congrArg natDegree h).symm.trans hdeg, h.symm⟩
    rw [he, Set.toFinset_card, card_rootSet_eq_natDegree
      (Algebra.IsSeparable.isSeparable K x) (Normal.splits inferInstance x), hdeg]
  rw [← himage, Set.ncard_coe_finset]
  rw [Set.ncard_eq_toFinset_card' good]
  change A.card = _
  rw [card_eq_sum_card_image μ A, sum_congr rfl hfiber, sum_const, nsmul_eq_mul, mul_comm]
  rfl

private lemma proper_degrees (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (s : ℕ) [NeZero s] :
    let L := Extension K p s
    Set.ncard {x : L | (minpoly K x).natDegree ≠ s} ≤
      ∑ j ∈ range (s / 2), Nat.card K ^ (j + 1) := by
  classical
  intro L
  let := Fintype.ofFinite L
  let q := Nat.card K
  let fixed (j : ℕ) := (X ^ (q ^ (j + 1)) - X : L[X]).roots.toFinset
  have hsub : {x : L | (minpoly K x).natDegree ≠ s} ⊆ ↑((range (s / 2)).biUnion fixed) := by
    intro x hx
    let f := minpoly K x
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hi := minpoly.irreducible hint
    have hn := minpoly.natDegree_pos hint
    have hdiv := hi.natDegree_dvd_finrank (Normal.splits inferInstance x)
    rw [finrank_extension] at hdiv
    obtain ⟨j, hj⟩ : ∃ j, f.natDegree = j + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine mem_biUnion.mpr ⟨j, mem_range.mpr (by
      have hd := half_of_proper_dvd hdiv hx (NeZero.pos s)
      change f.natDegree ≤ s / 2 at hd; omega), ?_⟩
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (X_pow_sub_X_ne_zero (Nat.one_lt_pow (by omega) Finite.one_lt_card))).mpr
    have h := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show f.natDegree ∣ j + 1 by rw [hj])
    have he := aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval K x)
    simpa [q, Polynomial.IsRoot] using he
  apply (Set.ncard_le_ncard hsub).trans
  rw [Set.ncard_coe_finset]
  exact (card_biUnion_le).trans (sum_le_sum fun j _ ↦ (Multiset.toFinset_card_le _).trans
    (((X ^ (q ^ (j + 1)) - X : L[X]).card_roots').trans_eq
      (natDegree_X_pow_sub_X (Nat.one_lt_pow (by omega) Finite.one_lt_card))))

/-- **Finite-field irreducible count with a remainder estimate.** Let $K$ be a finite field of
size $q$, let $s\ge2$ be an integer, and let $I$ count monic irreducibles in $K[X]$ of degree
$s$. Then $sI+q\le q^s\le sI+\sum_{d=1}^{\lfloor s/2\rfloor}q^d$. The remainder counts
elements of the degree-$s$ extension whose minimal polynomial has degree less than $s$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1, Theorem 5.1.9, p. 97. These finite bounds refine the stated
order of growth by counting the elements of smaller degree. -/
theorem monic_irreducible_count_remainder (K : Type*) [Field K] [Finite K] (s : ℕ) (hs : 2 ≤ s) :
    let I := Set.ncard {f : K[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = s}
    let q := Nat.card K
    s * I + q ≤ q ^ s ∧ q ^ s ≤ s * I + ∑ j ∈ range (s / 2), q ^ (j + 1) := by
  classical
  intro I q
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero s := ⟨by omega⟩
  let L := Extension K p s
  let A := {x : L | (minpoly K x).natDegree = s}
  have hf := degree_fibers K p s
  change A.ncard = s * I at hf
  have hb := proper_degrees K p s
  change Aᶜ.ncard ≤ _ at hb
  have hbase : Set.range (algebraMap K L) ⊆ Aᶜ := by
    rintro x ⟨a, rfl⟩
    change (minpoly K (algebraMap K L a)).natDegree ≠ s
    rw [minpoly.eq_X_sub_C, natDegree_X_sub_C]
    omega
  have hlo := Set.ncard_le_ncard hbase
  rw [Set.ncard_range_of_injective (algebraMap K L).injective] at hlo
  have hsum := Set.ncard_add_ncard_compl A
  change A.ncard + Aᶜ.ncard = Nat.card (Extension K p s) at hsum
  rw [natCard_extension, hf] at hsum
  exact ⟨hsum ▸ Nat.add_le_add_left hlo _, hsum ▸ Nat.add_le_add_left hb _⟩

/-- **Counting monic irreducibles by degree.** Let $K$ be any finite field, write $q=|K|$,
and take a natural number $s\ge2$. Let $I$ count the monic irreducible polynomials in $K[X]$
whose degree is $s$. Then $q^s/(2s)\le I\le q^s/s$: equivalently, without division or rounding,
$q^s\le2sI$ and $sI\le q^s$. In particular the set being counted is nonempty.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.1, Theorem 5.1.9, p. 97. The constants are explicit, and the
finite-field generalization mentioned after the theorem is included. -/
theorem monic_irreducible_count_bounds (K : Type*) [Field K] [Finite K] (s : ℕ) (hs : 2 ≤ s) :
    let S := {f : K[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = s}
    S.Nonempty ∧ Nat.card K ^ s ≤ 2 * (s * S.ncard) ∧ s * S.ncard ≤ Nat.card K ^ s := by
  classical
  intro S
  obtain ⟨hlo, hhi⟩ := monic_irreducible_count_remainder K s hs
  change s * S.ncard + Nat.card K ≤ Nat.card K ^ s at hlo
  change Nat.card K ^ s ≤ s * S.ncard + _ at hhi
  have hhalf := small_degrees_sum (q := Nat.card K) Finite.one_lt_card hs
  have hpos : 0 < Nat.card K ^ s := pow_pos Nat.card_pos _
  refine ⟨?_, by omega, by omega⟩
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Nat.mul_zero] at hhi
  omega

end FiniteField
