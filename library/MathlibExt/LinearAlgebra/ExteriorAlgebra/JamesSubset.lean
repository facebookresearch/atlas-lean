/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Products of the ordered subset sums in the James calculation

This is the calculation in the target algebra of the finite-stage pullback. It does not
construct the James-space cup product or the comparison with singular cohomology.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Proposition 3.22 and its proof, pp. 224–225. Page numbers here are those of that edition.
-/

public section

open MathlibExt

namespace AlgebraicTopology.JamesSubset

/-- **Ordered subset sums in the finite-stage James calculation.**
Let $a_1,\ldots,a_m$ belong to a multiplicative monoid with a commutative addition and zero.
Define $E_k$ by summing the products from all $k$-element subsets of positions, in each
product taking entries in increasing order. The empty product is one; entries may repeat.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the expressions in the
integral cohomology of a product of spheres. The ordered-list formulation is given here. -/
@[expose] def subsetSum {A : Type*} [Monoid A] [AddCommMonoid A] (l : List A) (k : ℕ) : A :=
  ((l.sublistsLen k).map List.prod).sum

@[simp] theorem subsetSum_zero {A : Type*} [Monoid A] [AddCommMonoid A] (l : List A) :
    subsetSum l 0 = 1 := by simp [subsetSum]

theorem subsetSum_of_length_lt {A : Type*} [Monoid A] [AddCommMonoid A] (l : List A) {k : ℕ}
    (h : l.length < k) : subsetSum l k = 0 := by simp [subsetSum, List.sublistsLen_of_length_lt h]

@[simp] theorem subsetSum_length {A : Type*} [Monoid A] [AddCommMonoid A] (l : List A) :
    subsetSum l l.length = l.prod := by simp [subsetSum]

private lemma cons_succ {A : Type*} [Semiring A] (x : A) (l : List A) (k : ℕ) :
    subsetSum (x :: l) (k + 1) = subsetSum l (k + 1) + x * subsetSum l k := by
  simp only [subsetSum, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, List.prod_cons, List.sum_map_mul_left]

/-- **Commutative specialization to elementary symmetric functions.**
If the entries are in a commutative semiring, the ordered sum of all length-$k$ subproducts
is the elementary symmetric function of the multiset of entries, including multiplicities.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the strictly commutative
case of the subset sums. Their identification for arbitrary entries is derived here. -/
theorem subsetSum_eq_esymm {A : Type*} [CommSemiring A] (l : List A) (k : ℕ) :
    subsetSum l k = (l : Multiset A).esymm k := by
  simp [subsetSum, Multiset.esymm, Multiset.powersetCard_coe, Function.comp_def]

section Weighted

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (q : R)

private lemma slide {l : List A} {x : A} (hx : ∀ y ∈ l, y * x = q • (x * y)) (k : ℕ) :
    subsetSum l k * x = q ^ k • (x * subsetSum l k) := by
  induction l generalizing k with
  | nil => cases k <;> simp [subsetSum]
  | cons y l ih =>
    have hyl := hx y List.mem_cons_self
    have ht (z) (hz : z ∈ l) := hx z (List.mem_cons_of_mem _ hz)
    cases k with
    | zero => simp
    | succ k =>
      rw [cons_succ, add_mul, ih ht, mul_assoc, ih ht, mul_smul_comm, ← mul_assoc y x,
        hyl, smul_mul_assoc, smul_smul, ← pow_succ, mul_add, smul_add, mul_assoc]

/-- **Multiplication of ordered subset sums for square-zero generators.**
Let $A$ be a unital algebra over a commutative semiring $R$. Suppose the entries of a finite
ordered list square to zero and satisfy $a_v a_u=q a_u a_v$ for $u<v$, for a fixed $q\in R$.
Write $E_k$ for the sum of the ordered length-$k$ subproducts.
Then $E_i E_j=\binom{i+j}{i}_q E_{i+j}$ for all nonnegative $i,j$, where the scalar is the
Gaussian binomial coefficient. This includes $i+j$ larger than the list length.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the integral commuting
and exterior calculations there. The Gaussian coefficient law for arbitrary $q,i,j$ is derived
here. -/
theorem subsetSum_mul (l : List A) (hs : ∀ x ∈ l, x * x = 0)
    (hc : l.Pairwise fun x y => y * x = q • (x * y)) (i j : ℕ) :
    subsetSum l i * subsetSum l j = gaussBinom q (i + j) i • subsetSum l (i + j) := by
  induction l generalizing i j with
  | nil =>
    have z (t : ℕ) : subsetSum ([] : List A) (t + 1) = 0 := by simp [subsetSum]
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j => rw [z, z, zero_mul, show i + 1 + (j + 1) = (i + 1 + j) + 1 by omega, z, smul_zero]
  | cons x l ih =>
    rcases List.pairwise_cons.mp hc with ⟨hx, hl⟩
    have hxx := hs x List.mem_cons_self
    have ht (z) (hz : z ∈ l) := hs z (List.mem_cons_of_mem _ hz)
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        have diag : (x * subsetSum l i) * (x * subsetSum l j) = 0 := by
          rw [mul_assoc, ← mul_assoc (subsetSum l i) x, slide q hx, smul_mul_assoc, mul_smul_comm,
            mul_assoc x, ← mul_assoc x x, hxx, zero_mul, smul_zero]
        have cross : subsetSum l (i + 1) * (x * subsetSum l j) =
            q ^ (i + 1) • (x * (subsetSum l (i + 1) * subsetSum l j)) := by
          rw [← mul_assoc, slide q hx, smul_mul_assoc, mul_assoc]
        rw [cons_succ x l i, cons_succ x l j, add_mul, mul_add, mul_add, diag, add_zero, cross,
          mul_assoc x (subsetSum l i), ih ht hl, ih ht hl, ih ht hl]
        rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by omega, cons_succ, gaussBinom_succ_succ]
        simp only [show i + (j + 1) = i + j + 1 by omega, show i + 1 + j = i + j + 1 by omega,
          mul_smul_comm, smul_smul, smul_add, add_smul]
        abel

end Weighted

@[simp] theorem subsetSum_one {A : Type*} [Monoid A] [AddCommMonoid A] (l : List A) :
    subsetSum l 1 = l.sum := by
  simp [subsetSum, List.sublistsLen_one, List.map_map, Function.comp_def]

private theorem gauss_one (N k : ℕ) : gaussBinom (1 : ℕ) N k = N.choose k := by
  induction N generalizing k with
  | zero => cases k <;> simp
  | succ N ih => cases k <;> simp [gaussBinom_succ_succ, ih, Nat.choose_succ_succ]

/-- **Binomial multiplication for commuting square-zero entries.**
For a finite list of pairwise commuting square-zero elements in a unital semiring, the
product of the ordered subset sums of lengths $i$ and $j$ equals $\binom{i+j}{i}$ times
the ordered subset sum of length $i+j$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the increasing-subset sums
in $\mathbb Z[\alpha_1,\ldots,\alpha_m]/(\alpha_1^2,\ldots,\alpha_m^2)$. The binomial product
law for these sums and its finite-list semiring form are derived here. -/
theorem commuting_mul {A : Type*} [Semiring A] (l : List A) (hs : ∀ x ∈ l, x * x = 0)
    (hc : l.Pairwise Commute) (i j : ℕ) :
    subsetSum l i * subsetSum l j = (i + j).choose i • subsetSum l (i + j) := by
  have hc' : l.Pairwise fun x y => y * x = (1 : ℕ) • (x * y) :=
    hc.imp (fun h => by simpa using h.eq.symm)
  simpa only [gauss_one] using subsetSum_mul (1 : ℕ) l hs hc' i j

/-- **The factorial formula for commuting square-zero entries.**
If the entries of a finite list in a unital semiring commute pairwise and square to zero,
the $k$th power of their sum is $k!$ times the sum of the ordered $k$-fold subproducts.
No division by $k!$ is involved.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, p. 225, for
$(\alpha_1+\cdots+\alpha_m)^m=m!\,\alpha_1\cdots\alpha_m$ in
$\mathbb Z[\alpha_1,\ldots,\alpha_m]/(\alpha_1^2,\ldots,\alpha_m^2)$, the case $k=m$. The
identity for every $k$ and every finite list of commuting square-zero elements of a unital
semiring is derived here. -/
theorem sum_pow {A : Type*} [Semiring A] (l : List A) (hs : ∀ x ∈ l, x * x = 0)
    (hc : l.Pairwise Commute) (k : ℕ) : l.sum ^ k = k.factorial • subsetSum l k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← subsetSum_one l, mul_smul_comm, commuting_mul l hs hc,
      Nat.choose_one_right, smul_smul, Nat.add_comm 1 k, Nat.mul_comm, Nat.factorial_succ]

private lemma even_step (N k : ℕ) : gaussBinom (-1 : ℤ) (N + 1) (2 * k + 2) =
    gaussBinom (-1 : ℤ) N (2 * k + 1) + gaussBinom (-1 : ℤ) N (2 * k + 2) := by
  rw [gaussBinom_succ_succ (-1 : ℤ) N (2 * k + 1),
    (show Even (2 * k + 1 + 1) from ⟨k + 1, by omega⟩).neg_one_pow, one_mul]

private lemma odd_step (N k : ℕ) : gaussBinom (-1 : ℤ) (N + 1) (2 * k + 1) =
    gaussBinom (-1 : ℤ) N (2 * k) - gaussBinom (-1 : ℤ) N (2 * k + 1) := by
  rw [gaussBinom_succ_succ, (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow]; ring

private def EvenRow (a : ℕ) := ∀ k : ℕ,
  gaussBinom (-1 : ℤ) (2 * a) (2 * k) = a.choose k ∧
    gaussBinom (-1 : ℤ) (2 * a) (2 * k + 1) = 0

private lemma nextOdd {a : ℕ} (h : EvenRow a) (k : ℕ) :
    gaussBinom (-1 : ℤ) (2 * a + 1) (2 * k) = a.choose k ∧
    gaussBinom (-1 : ℤ) (2 * a + 1) (2 * k + 1) = a.choose k := by
  refine ⟨?_, by rw [odd_step, (h k).1, (h k).2, sub_zero]⟩
  cases k with
  | zero => simp
  | succ k => rw [Nat.mul_succ, even_step, (h k).2, zero_add]; exact (h (k + 1)).1

-- Consecutive pairs of rows at minus one are determined by one ordinary Pascal row.
private lemma paired_rows (a : ℕ) : EvenRow a := by
  induction a with
  | zero =>
    intro k; cases k with
    | zero => decide
    | succ k => simp [Nat.mul_succ]
  | succ a ih =>
    have pairOdd := nextOdd ih
    intro k; rw [Nat.mul_succ]
    refine ⟨?_, by rw [odd_step (2 * a + 1), (pairOdd k).1, (pairOdd k).2, sub_self]⟩
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.mul_succ, even_step (2 * a + 1), (pairOdd k).2, Nat.choose_succ_succ, Nat.cast_add]
      congr 1; exact (pairOdd (k + 1)).1

private lemma minus_one (i j : ℕ) : gaussBinom (-1 : ℤ) (i + j) i =
    if Odd i ∧ Odd j then 0 else (((i / 2 + j / 2).choose (i / 2) : ℕ) : ℤ) := by
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' i <;> obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' j
  · subst i j
    rw [show 2 * a + 2 * b = 2 * (a + b) by omega, (paired_rows (a + b) a).1]; simp
  · subst i j
    rw [show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by omega, (nextOdd (paired_rows (a + b)) a).1]
    simp [show ¬Odd (2 * a) from by rintro ⟨x, hx⟩; omega, show (2 * b + 1) / 2 = b by omega]
  · subst i j
    rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by omega, (nextOdd (paired_rows (a + b)) a).2]
    simp [show ¬Odd (2 * b) from by rintro ⟨x, hx⟩; omega, show (2 * a + 1) / 2 = a by omega]
  · subst i j
    rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by omega, (paired_rows (a + b + 1) a).2]
    simp

/-- **Products of elementary sums of exterior generators.**
Take any ordered list of vectors in a module over a commutative ring. In its exterior algebra
let $E_k$ be the sum of the wedges from all increasing $k$-tuples of positions. The product
$E_i E_j$ is zero if both $i$ and $j$ are odd. Otherwise it is
$\binom{\lfloor i/2\rfloor+\lfloor j/2\rfloor}{\lfloor i/2\rfloor}E_{i+j}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, pp. 224–225, for the odd-sphere integral
exterior sums and the products with the first and second classes. The full formula for all
bidegrees and general vectors and coefficients is derived here. -/
theorem exterior_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (v : List M) (i j : ℕ) :
    let l := v.map (ExteriorAlgebra.ι R)
    subsetSum l i * subsetSum l j = if Odd i ∧ Odd j then 0 else
      (i / 2 + j / 2).choose (i / 2) • subsetSum l (i + j) := by
  intro l
  have h : ∀ x ∈ l, x * x = 0 := by
    rintro _ hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact ExteriorAlgebra.ι_sq_zero t
  have hc : l.Pairwise fun x y => y * x = (-1 : ℤ) • (x * y) := by
    apply List.pairwise_of_forall_mem_list
    rintro _ hx _ hy; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    simpa using eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap b a)
  rw [subsetSum_mul (-1 : ℤ) _ h hc, minus_one]; split <;> simp

/-- **Factorial normalization of the even-length exterior subset sums.**
Let $E_j$ be the ordered subset sums of the exterior generators of a finite list of vectors
over a commutative ring. For every $m\ge0$, $E_2^m=m!E_{2m}$ and
$E_1 E_2^m=m!E_{2m+1}$, even when the coefficient $m!$ is not a unit.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Proposition 3.22, p. 225, for the integral odd-sphere
relations with the first two pullback classes. The power identities for an arbitrary finite
list over a commutative ring are derived here. -/
theorem exterior_powers {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (v : List M) (m : ℕ) :
    let E := subsetSum (v.map (ExteriorAlgebra.ι R))
    E 2 ^ m = m.factorial • E (2 * m) ∧ E 1 * E 2 ^ m = m.factorial • E (2 * m + 1) := by
  intro E
  have ha (k : ℕ) : E 1 * E (2 * k) = E (2 * k + 1) := by
    simpa only [ite_eq_right (by rintro ⟨_, t, ht⟩; omega : ¬(Odd 1 ∧ Odd (2 * k))),
      show 1 / 2 = 0 by decide, Nat.zero_add, Nat.choose_zero_right, one_smul, Nat.add_comm 1]
      using exterior_mul v 1 (2 * k)
  have hb (k : ℕ) : E 2 * E (2 * k) = (k + 1) • E (2 * (k + 1)) := by
    simpa only [ite_eq_right (show ¬(Odd 2 ∧ Odd (2 * k)) from
      fun h => (by decide : ¬Odd 2) h.1),
      show 2 / 2 = 1 by decide, show (2 * k) / 2 = k by omega, Nat.choose_one_right,
      Nat.add_comm 1 k, show 2 + 2 * k = 2 * (k + 1) by omega] using exterior_mul v 2 (2 * k)
  suffices h : E 2 ^ m = m.factorial • E (2 * m) by rw [h, mul_smul_comm, ha]; exact ⟨rfl, rfl⟩
  induction m with
  | zero => simp [E]
  | succ m ih => rw [pow_succ', ih, mul_smul_comm, hb, smul_smul, Nat.mul_comm, Nat.factorial_succ]

end AlgebraicTopology.JamesSubset
