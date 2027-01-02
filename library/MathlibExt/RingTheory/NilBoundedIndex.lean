/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Nil algebras of bounded index in characteristic zero

Let `K` be a field of characteristic zero, and let `S` be a non-unital subalgebra of a `K`-algebra
such that `a ^ k = 0` for every `a ∈ S`. Then every product of sufficiently many elements of `S` is
zero, and the number of factors needed depends only on `k`.

## Main results

* `MathlibExt.RingTheory.nil_bounded_index`: for each `k` there is an `H`, the same for all such
  `S`, such that every product of `H` elements of `S` is zero. The proof takes `H = 2 ^ k - 1`.

## Outline of the proof

Let `I` be a subspace of the algebra that is stable under left and right multiplication by `S`. We
show by induction on `k` that, if `I` contains `a ^ k` for every `a ∈ S`, then it contains every
product of `2 ^ k - 1` elements of `S`. The theorem is the case `I = 0`; working modulo `I` replaces
passing to quotients of `S`. For the step from `k` to `k + 1`, let `x, y, z ∈ S`.

* As `(x + t • y) ^ (k + 1) ∈ I` for every scalar `t`, the coefficient of `t` lies in `I` too: it is
  the sum of `x ^ i * y * x ^ (k - i)` over `i ≤ k`.
* Consider the sum of `x ^ i * z * y ^ j * x ^ (k - i) * y ^ (k - j)` over `i, j ≤ k`. By the first
  step, the terms with a given `j` add up to an element of `I`, and so do those with a given
  `i < k`. The terms with `i = k` add up to `(k + 1) • (x ^ k * z * y ^ k)`, so
  `x ^ k * z * y ^ k ∈ I`, as `k + 1` is invertible in `K`.
* The `a` with `a * z * y ^ k ∈ I` for all `y, z ∈ S` form a subspace that is again stable under
  `S`, and it contains every `x ^ k`. So, by induction, it contains every product `p` of
  `2 ^ k - 1` elements of `S`. In the same way, `y ^ k` can then be replaced by any such product
  `q`: we get `p * z * q ∈ I`. So `I` contains every product of
  `2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1` elements of `S`.

## References

* M. Nagata, *On the nilpotency of nil-algebras*, J. Math. Soc. Japan 4 (1952), 296–301
* G. Higman, *On a conjecture of Nagata*, Proc. Cambridge Philos. Soc. 52 (1956), 1–4
-/

public section

open Finset Polynomial

namespace MathlibExt.RingTheory

section Relative

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- For linear `f`, `f ((x + t • y) ^ n)` is a polynomial in `t`, with these first coefficients. -/
private lemma exists_polynomial_eval_eq (x y : A) (n : ℕ) (f : A →ₗ[K] K) :
    ∃ q : K[X], (∀ t, q.eval t = f ((x + t • y) ^ n)) ∧ q.coeff 0 = f (x ^ n) ∧
      q.coeff 1 = f (∑ i ∈ range n, x ^ i * y * x ^ (n - 1 - i)) := by
  induction n generalizing f with
  | zero => exact ⟨C (f 1), by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, hp0, hp1⟩ := ih (f ∘ₗ LinearMap.mulRight K x)
    obtain ⟨q, hq, hq0, -⟩ := ih (f ∘ₗ LinearMap.mulRight K y)
    have h : ∑ i ∈ range n, x ^ i * y * x ^ (n - i) =
        ∑ i ∈ range n, x ^ i * y * x ^ (n - 1 - i) * x := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mul_assoc _ _ x, ← pow_succ, show n - 1 - i + 1 = n - i by grind]
    exact ⟨p + X * q, fun t ↦ by simp [hp, hq, pow_succ, mul_add], by simp [hp0, pow_succ],
      by simp [hp1, hq0, sum_range_succ, h]⟩

/-- If a subspace contains `(x + t • y) ^ n` for every `t`, it contains the coefficient of `t`. -/
private lemma sum_pow_mul_mul_pow_mem [Infinite K] (I : Submodule K A) (n : ℕ) (x y : A)
    (h : ∀ t : K, (x + t • y) ^ n ∈ I) :
    ∑ i ∈ range n, x ^ i * y * x ^ (n - 1 - i) ∈ I := by
  by_contra hc
  obtain ⟨f, hf, hI⟩ := Submodule.exists_le_ker_of_notMem hc
  obtain ⟨q, hq, -, hq1⟩ := exists_polynomial_eval_eq x y n f
  have hq0 : q = 0 := Polynomial.funext fun t ↦ by simpa [hq] using hI (h t)
  exact hf (by rw [← hq1, hq0, coeff_zero])

variable [CharZero K] {S : NonUnitalSubalgebra K A}

/-- If `I` is stable under `S` and contains every `a ^ (k + 1)`, it contains `x ^ k * z * y ^ k`. -/
private lemma pow_mul_mul_pow_mem {I : Submodule K A} (hl : ∀ s ∈ S, ∀ a ∈ I, s * a ∈ I)
    (hr : ∀ s ∈ S, ∀ a ∈ I, a * s ∈ I) {k : ℕ} (h : ∀ a ∈ S, a ^ (k + 1) ∈ I) {x y z : A}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : x ^ k * z * y ^ k ∈ I := by
  have hS (n : ℕ) {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a * b ^ n ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [pow_succ, mul_assoc] using mul_mem ih hb
  have hIr (n : ℕ) {a b : A} (ha : a ∈ I) (hb : b ∈ S) : a * b ^ n ∈ I := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [pow_succ, mul_assoc] using hr b hb _ ih
  have hIl (n : ℕ) {a b : A} (ha : a ∈ I) (hb : b ∈ S) : b ^ n * a ∈ I := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [pow_succ', mul_assoc] using hl b hb _ ih
  have hlin {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
      ∑ i ∈ range (k + 1), a ^ i * b * a ^ (k - i) ∈ I :=
    sum_pow_mul_mul_pow_mem I (k + 1) a b fun t ↦ h _ (add_mem ha (SMulMemClass.smul_mem t hb))
  have key : ∑ i ∈ range (k + 1),
      x ^ i * (z * ∑ j ∈ range (k + 1), y ^ j * x ^ (k - i) * y ^ (k - j)) ∈ I := by
    have := I.sum_mem fun j (_ : j ∈ range (k + 1)) ↦ hIr (k - j) (hlin hx (hS j hz hy)) hy
    simp only [sum_mul, mul_sum, mul_assoc] at this ⊢
    rwa [sum_comm]
  rw [sum_range_succ, I.add_mem_iff_right (I.sum_mem fun i hi ↦ hIl i (hl z hz _ (hlin hy ?_)) hx)]
    at key
  · have e : ∑ j ∈ range (k + 1), y ^ j * x ^ (k - k) * y ^ (k - j) =
        ((k + 1 : ℕ) : K) • y ^ k := by
      simpa [Algebra.smul_def] using geom_sum₂_self y (k + 1)
    rwa [e, mul_smul_comm, mul_smul_comm, I.smul_mem_iff (Nat.cast_ne_zero.2 k.succ_ne_zero),
      ← mul_assoc] at key
  · obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by grind⟩
    rw [hm, pow_succ']
    exact hS m hx hx

/-- If `I` is stable under `S` and contains every `a ^ k`, it contains all products of `2 ^ k - 1`
elements of `S`. -/
private lemma list_prod_mem {k : ℕ} {I : Submodule K A} (hl : ∀ s ∈ S, ∀ a ∈ I, s * a ∈ I)
    (hr : ∀ s ∈ S, ∀ a ∈ I, a * s ∈ I) (h : ∀ a ∈ S, a ^ k ∈ I) {l : List A}
    (hlen : l.length = 2 ^ k - 1) (hlS : ∀ a ∈ l, a ∈ S) : l.prod ∈ I := by
  induction k generalizing I l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simpa using h 0 (zero_mem S)
  | succ k ih =>
    obtain ⟨l₁, c, l₂, rfl, h₁, h₂⟩ : ∃ l₁ c l₂, l = l₁ ++ c :: l₂ ∧ l₁.length = 2 ^ k - 1 ∧
        l₂.length = 2 ^ k - 1 := by
      have : 2 ^ k - 1 < l.length := by grind
      exact ⟨l.take (2 ^ k - 1), l[2 ^ k - 1], l.drop (2 ^ k - 1 + 1), by simp, by grind, by grind⟩
    obtain ⟨J₁, hJ₁⟩ : ∃ J : Submodule K A, ∀ a, a ∈ J ↔ ∀ s ∈ S, ∀ y ∈ S, a * s * y ^ k ∈ I :=
      ⟨⨅ s ∈ S, ⨅ y ∈ S, I.comap (LinearMap.mulRight K (s * y ^ k)), by simp⟩
    have H₁ : l₁.prod ∈ J₁ := by
      refine ih (fun t ht a ha ↦ (hJ₁ _).2 fun s hs y hy ↦ ?_)
        (fun t ht a ha ↦ (hJ₁ _).2 fun s hs y hy ↦ ?_)
        (fun x hx ↦ (hJ₁ _).2 fun s hs y hy ↦ pow_mul_mul_pow_mem hl hr h hx hy hs) h₁ (by grind)
      · simpa only [mul_assoc] using hl t ht _ ((hJ₁ a).1 ha s hs y hy)
      · simpa only [mul_assoc] using (hJ₁ a).1 ha _ (mul_mem ht hs) y hy
    obtain ⟨J₂, hJ₂⟩ : ∃ J : Submodule K A, ∀ b, b ∈ J ↔ ∀ s ∈ S, l₁.prod * (s * b) ∈ I :=
      ⟨⨅ s ∈ S, I.comap (LinearMap.mulLeft K (l₁.prod * s)), by simp⟩
    have H₂ : l₂.prod ∈ J₂ := by
      refine ih (fun t ht b hb ↦ (hJ₂ _).2 fun s hs ↦ ?_) (fun t ht b hb ↦ (hJ₂ _).2 fun s hs ↦ ?_)
        (fun y hy ↦ (hJ₂ _).2 fun s hs ↦ ?_) h₂ (by grind)
      · simpa only [mul_assoc] using (hJ₂ b).1 hb _ (mul_mem hs ht)
      · simpa only [mul_assoc] using hr t ht _ ((hJ₂ b).1 hb s hs)
      · simpa only [mul_assoc] using (hJ₁ _).1 H₁ s hs y hy
    simpa using (hJ₂ _).1 H₂ c (hlS c (by simp))

end Relative

variable (K : Type*) [Field K] [CharZero K]

/- Nil algebras of bounded index are nilpotent in characteristic zero (the Nagata–Higman theorem):
for a field `K` of characteristic zero and a natural number `k` there is a natural number `H` such
that, for every `K`-algebra `A` (in `Type`) and every non-unital subalgebra `S` of `A` with
`a ^ k = 0` for all `a ∈ S`, every product of `H` elements of `S` is zero; the same `H` works for
all `A` and all `S`.

Source: M. Nagata, *On the nilpotency of nil-algebras*, J. Math. Soc. Japan 4 (1952), 296–301;
G. Higman, *On a conjecture of Nagata*, Proc. Cambridge Philos. Soc. 52 (1956), 1–4. -/
/-- Nagata–Higman: in char 0, products of `H` elements of `S` vanish if `a ^ k = 0` on `S`. -/
theorem nil_bounded_index (k : ℕ) : ∃ H : ℕ, ∀ (A : Type) [Ring A] [Algebra K A]
    (S : NonUnitalSubalgebra K A), (∀ a ∈ S, a ^ k = 0) →
      ∀ l : List A, l.length = H → (∀ a ∈ l, a ∈ S) → l.prod = 0 :=
  ⟨2 ^ k - 1, fun _ _ _ _ h _ hlen hlS ↦ by
    simpa using list_prod_mem (I := ⊥) (by simp) (by simp) (by simpa using h) hlen hlS⟩

end MathlibExt.RingTheory
