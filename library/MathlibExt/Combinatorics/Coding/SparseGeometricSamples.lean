/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Sparse polynomials from consecutive geometric evaluations

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(1), pp. 262–263, asks for finite-field sparse
uniqueness from at least $2t$ geometric samples. Here uniqueness is proved over any field with
suitable nodes, and a collision at $2t-1$ points proves sharpness.
-/

namespace MathlibExt.Combinatorics.Coding

open Polynomial Finset

variable {F : Type*} [Field F]

private lemma zero_of_geometric_moments {α : F} {n : ℕ} (ha : α ≠ 0)
    (hinj : Function.Injective fun j : Fin n ↦ α ^ (j : ℕ)) (h : F[X]) (hh : h.degree < n)
    (hm : ∀ k : Fin h.support.card, h.eval (α ^ ((k : ℕ) + 1)) = 0) : h = 0 := by
  classical
  let e := (h.support.orderIsoOfFin rfl).toEquiv
  let z (i : Fin h.support.card) := α ^ (e i).val
  let v (i : Fin h.support.card) := h.coeff (e i).val * z i
  have he (i) : (e i).val < n :=
    WithBot.coe_lt_coe.mp ((le_degree_of_mem_supp _ (e i).property).trans_lt hh)
  have hz : Function.Injective z := by
    intro i j hij
    have hij' := hinj (a₁ := ⟨_, he i⟩) (a₂ := ⟨_, he j⟩) hij
    exact e.injective (Subtype.ext (congrArg Fin.val hij'))
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz (fun k ↦ by
    calc
      (∑ i, v i * z i ^ (k : ℕ)) = ∑ i, h.coeff (e i).val * (α ^ (k.val + 1)) ^ (e i).val := by
        apply sum_congr rfl
        intro i _
        dsimp only [v, z]
        rw [mul_assoc, ← pow_succ', ← pow_mul, Nat.mul_comm (e i).val, pow_mul]
      _ = ∑ j ∈ h.support, h.coeff j * (α ^ (k.val + 1)) ^ j :=
        (e.sum_comp (fun j : h.support ↦ h.coeff j.val * (α ^ (k.val + 1)) ^ j.val)).trans
          (sum_coe_sort h.support (fun j ↦ h.coeff j * (α ^ (k.val + 1)) ^ j))
      _ = 0 := by simpa only [eval_eq_sum, sum_def] using hm k)
  by_contra hne
  obtain ⟨j, hj⟩ := support_nonempty.mpr hne
  obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
  have hz' : z i ≠ 0 := pow_ne_zero _ ha
  have hzero : h.coeff (e i).val = 0 := (mul_eq_zero.mp (congrFun hv i)).resolve_right hz'
  exact mem_support_iff.mp hj (by simpa only [hi] using hzero)

/-- **Uniqueness from geometric samples.** Over a field $F$, let $n,t,ℓ$ be natural numbers
with $2t≤ℓ$. Choose $α≠0$ such that its powers with exponents from $0$ through $n-1$ are
pairwise distinct (an empty range when $n=0$). Suppose two polynomials over $F$ have degree
less than $n$ and at most $t$ nonzero coefficients each. If their values agree at every point
$α^{k+1}$ for $0≤k<ℓ$, then the polynomials are equal.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(1), pp. 262–263 (finite-field uniqueness). -/
public theorem sparse_geometric_samples_unique {n t ℓ : ℕ} {α : F} (ha : α ≠ 0)
    (hinj : Function.Injective fun j : Fin n ↦ α ^ (j : ℕ)) (hℓ : 2 * t ≤ ℓ)
    {p q : F[X]} (hp : p.degree < n) (hq : q.degree < n)
    (hsp : p.support.card ≤ t) (hsq : q.support.card ≤ t)
    (hs : ∀ k : Fin ℓ, p.eval (α ^ ((k : ℕ) + 1)) = q.eval (α ^ ((k : ℕ) + 1))) : p = q := by
  classical
  have hdeg := (degree_sub_le p q).trans_lt (max_lt hp hq)
  have hsub : (p - q).support ⊆ p.support ∪ q.support := by
    simpa only [sub_eq_add_neg, support_neg] using (support_add (p := p) (q := -q))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  apply sub_eq_zero.mp (zero_of_geometric_moments ha hinj (p - q) hdeg ?_)
  intro k
  rw [eval_sub, sub_eq_zero]
  exact hs ⟨k.val, by have := k.isLt; omega⟩

/-- **Multiplicative-order form of sparse uniqueness.** Let $F$ be a field, $n,t,ℓ$ natural
numbers, and $α$ a nonzero element of multiplicative order at least $n$. For any prescribed
$ℓ$ field values with $ℓ≥2t$, at most one polynomial of degree less than $n$ with at most $t$
nonzero coefficients takes those successive values at $α,α^2,\ldots,α^ℓ$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(1), pp. 262–263, asks for this at-most-one
assertion over a finite field. Here the multiplicative-order criterion works over any field. -/
public theorem subsingleton_sparse_geometric_fiber {n t ℓ : ℕ} {α : F} (ha : α ≠ 0)
    (ho : n ≤ orderOf α) (hℓ : 2 * t ≤ ℓ) (β : Fin ℓ → F) :
    Set.Subsingleton {p : F[X] | p.degree < n ∧ p.support.card ≤ t ∧
      ∀ k : Fin ℓ, p.eval (α ^ ((k : ℕ) + 1)) = β k} := by
  rintro p ⟨hp, hsp, hpe⟩ q ⟨hq, hsq, hqe⟩
  have hinj : Function.Injective fun j : Fin n ↦ α ^ (j : ℕ) := by
    intro i j h
    exact Fin.ext (pow_injOn_Iio_orderOf (i.isLt.trans_le ho) (j.isLt.trans_le ho) h)
  exact sparse_geometric_samples_unique ha hinj hℓ hp hq hsp hsq fun k ↦ (hpe k).trans (hqe k).symm

private lemma band_bounds (h : F[X]) (t b : ℕ) :
    let r := ∑ i ∈ range t, monomial (b + i) (h.coeff (b + i))
    r.support.card ≤ t ∧ r.degree < (b + t : ℕ) := by
  classical
  intro r
  have hs : r.support ⊆ (range t).image (b + ·) := by
    intro j hj
    by_contra hn
    apply mem_support_iff.mp hj
    rw [show r = _ from rfl, finsetSum_coeff]
    apply sum_eq_zero
    intro i hi
    have hij : b + i ≠ j := fun he ↦ hn (mem_image.mpr ⟨i, hi, he⟩)
    rw [coeff_monomial, Finsupp.single_eq_of_ne hij.symm]
  refine ⟨(card_le_card hs).trans (card_image_le.trans (card_range t).le), ?_⟩
  apply (degree_lt_iff_coeff_zero ..).mpr
  intro j hj
  by_contra hn
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (hs (mem_support_iff.mpr hn))
  have := mem_range.mp hi
  omega

/-- **One fewer sample does not suffice.** Let $F$ be any field and $1≤t$ with $2t≤n$.
For every choice of $2t-1$ evaluation points in $F$, there are two distinct polynomials of
degree less than $n$, each with at most $t$ nonzero coefficients, that agree at all those
points. In particular this applies to the first $2t-1$ geometric samples.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.2(1), pp. 262–263 (the sufficient sample count;
this sharpness statement complements it). -/
public theorem sparse_samples_collision {t n : ℕ} (ht : 0 < t) (hn : 2 * t ≤ n)
    (x : Fin (2 * t - 1) → F) : ∃ p q : F[X], p ≠ q ∧ p.support.card ≤ t ∧ q.support.card ≤ t ∧
      p.degree < n ∧ q.degree < n ∧ ∀ i, p.eval (x i) = q.eval (x i) := by
  classical
  let h := ∏ i, (X - C (x i))
  have hne : h ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (x i)
  have hd : h.natDegree = 2 * t - 1 := by
    rw [show h = _ from rfl, natDegree_prod _ _ (fun i _ ↦ X_sub_C_ne_zero (x i))]
    simp
  let band (b : ℕ) := ∑ j ∈ range t, monomial (b + j) (h.coeff (b + j))
  have hsplit : h = band 0 + band t := by
    simpa only [band, zero_add, sum_range_add] using h.as_sum_range' (t + t) (by omega)
  have he : band 0 - -band t = h := by simpa only [sub_neg_eq_add] using hsplit.symm
  have h₀ := band_bounds h t 0
  have h₁ := band_bounds h t t
  refine ⟨band 0, -band t, fun heq ↦ hne (he ▸ sub_eq_zero.mpr heq), h₀.1, ?_, ?_, ?_, ?_⟩
  · simpa only [support_neg] using h₁.1
  · exact h₀.2.trans_le (by exact_mod_cast (show 0 + t ≤ n by omega))
  · rw [degree_neg]; exact h₁.2.trans_le (by exact_mod_cast (show t + t ≤ n by omega))
  · intro i
    rw [← sub_eq_zero, ← eval_sub, he, show h = _ from rfl, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)

end MathlibExt.Combinatorics.Coding
