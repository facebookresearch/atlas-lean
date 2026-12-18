/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeII
import all MathlibExt.NumberTheory.AlternatingHyperharmonicTypeII
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite sums for type I and III alternating hyperharmonic numbers

Both formulas use the same kernel: starting with a partial sum, each further summation
multiplies by an alternating sign. The kernel splits into four polynomials according to the
signs at its two endpoints. On each step only two of them are nonzero. The ordinary power
sums come from the type II formula; the alternating ones come from taking a half-step
difference of the same polynomial.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Li's coefficients $c_1(m, j)$.** For natural numbers $m$ and $j$, the rational number
$c_1(m, j)$ is
$\frac{1}{2(m+1)} \sum_{k=0}^{m-j} \binom{m+1}{k} B_k 2^k \binom{m+1-k}{j} (-1)^{m-k-j}$ when
$j \le m$ and $0$ otherwise, where $B_i$ denotes the Bernoulli numbers with the convention
$B_1 = +\frac{1}{2}$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 4. -/
public def liCoeffC1 (m j : ℕ) : ℚ :=
  if j ≤ m then 1 / (2 * ((m + 1 : ℕ) : ℚ)) * ∑ k ∈ range (m - j + 1),
    ((m + 1).choose k : ℚ) * bernoulli' k * 2 ^ k * ((m + 1 - k).choose j : ℚ) * (-1) ^ (m - k - j)
  else 0

/-- **Li's coefficients $d_1(m, j)$.** For natural numbers $m$ and $j$,
$d_1(m, j) = \sum_{k=j}^{m} \binom{k}{j} (-1)^{k-j} c_1(m, k)$, where $c_1$ denotes Li's
coefficients $c_1(m, k)$; in particular $d_1(m, j) = 0$ when $j > m$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 4. -/
public def liCoeffD1 (m j : ℕ) : ℚ :=
  ∑ k ∈ Icc j m, (k.choose j : ℚ) * (-1) ^ (k - j) * liCoeffC1 m k

/-- **Li's coefficients $b_1(r, m, j, k)$.** These rational numbers, indexed by natural numbers
$r, m, j, k$, are defined by recursion on $r$ from Li's coefficients $c$, $d$, $c_1$ and $d_1$.
All values $b_1(0, m, j, k)$ are $0$, $b_1(1, 0, 0, 2) = 1$, and all other values
$b_1(1, m, j, k)$ are $0$. For $s \ge 1$ let $G = \lfloor (s-1)/2 \rfloor$ and
$b(m, j, k) = b_1(s, m, j, k)$; then $b_1(s+1, m, j, k)$ is $0$ except in the following cases.

If $s$ is odd: for $k = 0$ the value is $\sum_{l=m}^{G} b(l, j, 2)\, c_1(l, m)$ when
$1 \le m \le G$ and $j \le G - m$, and $\sum_{l=0}^{G-j} b(l, j, 2)\, c_1(l, 0)$ when $m = 0$ and
$j \le G$. For $k = 1$ the value is $\sum_{l=m-1}^{G-1} b(l, j, 3)\, c(l, m)$ when
$1 \le m \le G$ and $j \le G - m$, and $S_1 + S_2 + b(0, j, 3) - S_3$ when $m = 0$ and $j \le G$,
where $S_1$ is the sum of $b(m', j_1, 2)\, d_1(m', j - j_1)$ over the pairs of natural numbers
$(m', j_1)$ with $m' \le G$, $j_1 \le G - m'$, $j_1 < j$ and $j - j_1 \le m'$,
$S_2 = \sum_{m'=0}^{G-j} b(m', j, 2)\, d_1(m', 0)$, and $S_3$ is the sum of
$b(m', j_1, 3)\, d(m', j - j_1)$ over the pairs with $m' < G$, $j_1 < G - m'$, $j_1 < j$ and
$j - j_1 \le m' + 1$.

If $s$ is even: for $k = 2$ the value is $\sum_{l=m-1}^{G} b(l, j, 0)\, c(l, m)$ when
$1 \le m \le G + 1$ and $j \le G + 1 - m$, and $-T_1 + T_2 + b(0, j, 0) + T_3$ when $m = 0$ and
$j \le G + 1$, where $T_1$ is the sum of $b(m', j_1, 0)\, d(m', j - j_1)$ over the pairs of
natural numbers $(m', j_1)$ with $m' \le G$, $j_1 \le G - m'$, $j_1 < j$ and $j - j_1 \le m' + 1$,
$T_2$ is the sum of $b(m', j, 1)\, d_1(m', 0)$ over $0 \le m' \le \max(G - j, 0)$, and $T_3$ is
the sum of $b(m', j_1, 1)\, d_1(m', j - j_1)$ over the pairs with $m' \le G$, $j_1 \le G - m'$,
$j_1 < j$ and $j - j_1 \le m'$. For $k = 3$ the value is $\sum_{l=m}^{G} b(l, j, 1)\, c_1(l, m)$
when $1 \le m \le G$ and $j \le G - m$, and $\sum_{l=0}^{G-j} b(l, j, 1)\, c_1(l, 0)$ when
$m = 0$ and $j \le G$.

In particular $b_1(r, m, j, 0) = b_1(r, m, j, 1) = 0$ for odd $r$,
$b_1(r, m, j, 2) = b_1(r, m, j, 3) = 0$ for even $r$, and $b_1(r, m, j, 3) = 0$ for odd $r$ when
$m + j = \lfloor (r-1)/2 \rfloor$. In Lemma 6 the second argument of $b_1$ is the exponent of $n$
and the third is the shift of $p$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Definition 5 (with `c, d, c₁, d₁` from Definition 4). -/
public def liCoeffB1 : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, _ => 0
  | 1, m, j, k => if m = 0 ∧ j = 0 ∧ k = 2 then 1 else 0
  | r + 2, m, j, k =>
    let G := r / 2
    let P := liCoeffB1 (r + 1)
    if r % 2 = 0 then
      -- the paper's `r = r + 1` is odd: new values of types 0 and 1
      if k = 0 then
        if 1 ≤ m ∧ m ≤ G ∧ j ≤ G - m then ∑ l ∈ Icc m G, P l j 2 * liCoeffC1 l m
        else if m = 0 ∧ j ≤ G then ∑ l ∈ range (G - j + 1), P l j 2 * liCoeffC1 l 0
        else 0
      else if k = 1 then
        if 1 ≤ m ∧ m ≤ G ∧ j ≤ G - m then ∑ l ∈ Icc (m - 1) (G - 1), P l j 3 * liCoeffC l m
        else if m = 0 ∧ j ≤ G then
          (∑ m' ∈ range (G + 1), ∑ j₁ ∈ range (G - m' + 1),
              if j₁ < j ∧ j - j₁ ≤ m' then P m' j₁ 2 * liCoeffD1 m' (j - j₁) else 0) +
            (∑ m' ∈ range (G - j + 1), P m' j 2 * liCoeffD1 m' 0) + P 0 j 3 -
            ∑ m' ∈ range G, ∑ j₁ ∈ range (G - m'),
              if j₁ < j ∧ j - j₁ ≤ m' + 1 then P m' j₁ 3 * liCoeffD m' (j - j₁) else 0
        else 0
      else 0
    else
      -- the paper's `r = r + 1` is even: new values of types 2 and 3
      if k = 2 then
        if 1 ≤ m ∧ m ≤ G + 1 ∧ j ≤ G + 1 - m then ∑ l ∈ Icc (m - 1) G, P l j 0 * liCoeffC l m
        else if m = 0 ∧ j ≤ G + 1 then
          -(∑ m' ∈ range (G + 1), ∑ j₁ ∈ range (G - m' + 1),
              if j₁ < j ∧ j - j₁ ≤ m' + 1 then P m' j₁ 0 * liCoeffD m' (j - j₁) else 0) +
            (∑ m' ∈ range (G - j + 1), P m' j 1 * liCoeffD1 m' 0) + P 0 j 0 +
            ∑ m' ∈ range (G + 1), ∑ j₁ ∈ range (G - m' + 1),
              if j₁ < j ∧ j - j₁ ≤ m' then P m' j₁ 1 * liCoeffD1 m' (j - j₁) else 0
        else 0
      else if k = 3 then
        if 1 ≤ m ∧ m ≤ G ∧ j ≤ G - m then ∑ l ∈ Icc m G, P l j 1 * liCoeffC1 l m
        else if m = 0 ∧ j ≤ G then ∑ l ∈ range (G - j + 1), P l j 1 * liCoeffC1 l 0
        else 0
      else 0

end

-- Including the constant term makes the half-step difference particularly simple.
private noncomputable def scaledB (m : ℕ) (x : ℚ) :=
  (2 : ℚ) ^ (m + 1) * (Polynomial.bernoulli (m + 1)).eval (1 + x / 2)

private theorem scaledB_expand (m : ℕ) (x : ℚ) :
    scaledB m x = ∑ k ∈ range (m + 2),
      ((m + 1).choose k : ℚ) * bernoulli' k * 2 ^ k * x ^ (m + 1 - k) := by
  rw [scaledB, ← sub_neg_eq_add, Polynomial.bernoulli_eval_one_sub, Polynomial.bernoulli]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h : m + 1 = k + (m + 1 - k) := by have := mem_range.mp hk; omega
  rw [bernoulli'_eq_bernoulli, neg_pow (x / 2), div_pow]
  conv_lhs =>
    lhs; rw [h, pow_add]
  conv_lhs =>
    rhs; lhs; rw [h, pow_add]
  have hs : (-1 : ℚ) ^ (m + 1 - k) * (-1) ^ (m + 1 - k) = 1 := by
    rw [← mul_pow]; norm_num
  field_simp
  linear_combination ((m + 1).choose k : ℚ) * bernoulli k *
    x ^ (m + 1 - k) * hs

private noncomputable def altPoly (m : ℕ) (x : ℚ) :=
  1 / (2 * ((m + 1 : ℕ) : ℚ)) * (scaledB m x - scaledB m (x - 1))

private theorem altPoly_add (m : ℕ) (x : ℚ) : altPoly m x + altPoly m (x - 1) = x ^ m := by
  unfold altPoly scaledB
  rw [← mul_add, sub_add_sub_cancel, show 1 + (x - 1 - 1) / 2 = x / 2 by ring,
    Polynomial.bernoulli_eval_one_add, Nat.add_sub_cancel, ← mul_sub,
    add_sub_cancel_left]
  rw [div_pow, pow_succ]
  field_simp

private theorem pow_sub_pred (x : ℚ) (a : ℕ) :
    x ^ (a + 1) - (x - 1) ^ (a + 1) = ∑ j ∈ range (a + 1),
      ((a + 1).choose j : ℚ) * (-1) ^ (a - j) * x ^ j := by
  rw [sub_eq_add_neg x 1, add_pow, sum_range_succ, ← neg_sub, add_sub_assoc]
  simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, sub_self, add_zero,
    ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [show a + 1 - j = a - j + 1 by have := mem_range.mp hj; omega, pow_succ]
  ring

private theorem altPoly_expand (m R : ℕ) (hm : m < R) (x : ℚ) :
    altPoly m x = ∑ j ∈ range R, liCoeffC1 m j * x ^ j := by
  let f (k j : ℕ) := ((m + 1).choose k : ℚ) * bernoulli' k * 2 ^ k *
    ((m + 1 - k).choose j : ℚ) * (-1) ^ (m - k - j)
  rw [altPoly, scaledB_expand, scaledB_expand, ← sum_sub_distrib, sum_range_succ]
  simp only [tsub_self, pow_zero, sub_self, add_zero]
  calc
    _ = ∑ k ∈ range (m + 1), ∑ j ∈ range R,
        (1 / (2 * ((m + 1 : ℕ) : ℚ))) * (if k + j ≤ m then f k j else 0) * x ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [← mul_sub, show m + 1 - k = m - k + 1 by omega, pow_sub_pred, mul_sum, mul_sum]
      calc
        _ = ∑ j ∈ range (m - k + 1), (1 / (2 * ((m + 1 : ℕ) : ℚ))) *
            (if k + j ≤ m then f k j else 0) * x ^ j := by
          refine sum_congr rfl fun j hj => ?_
          rw [ite_eq_left (by have := mem_range.mp hj; omega)]
          unfold f
          rw [show m + 1 - k = m - k + 1 by omega]
          ring
        _ = _ := by
          refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
          rw [ite_eq_right (by simp only [mem_range] at hj; omega), mul_zero, zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, ← mul_sum, liCoeffC1]
      by_cases h : j ≤ m
      · rw [ite_eq_left h]
        congr 2
        symm
        refine (sum_congr (s₁ := range (m - j + 1)) rfl fun k hk =>
          (ite_eq_left (by have := mem_range.mp hk; omega : k + j ≤ m) :
            (if k + j ≤ m then f k j else 0) = _).symm).trans ?_
        refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
        exact ite_eq_right (by simp only [mem_range] at hk; omega)
      · simp [h, show ∀ k, ¬ k + j ≤ m by intro; omega]

private theorem altPoly_shift (m R : ℕ) (hm : m < R) (x : ℚ) :
    altPoly m (x - 1) = ∑ j ∈ range R, liCoeffD1 m j * x ^ j := by
  rw [altPoly_expand m (m + 1) (by omega)]
  calc
    _ = ∑ k ∈ range (m + 1), ∑ j ∈ range R,
        ((k.choose j : ℚ) * (-1) ^ (k - j) * liCoeffC1 m k) * x ^ j := by
      refine sum_congr rfl fun k hk => ?_
      rw [sub_eq_add_neg, add_pow, mul_sum]
      calc
        _ = ∑ j ∈ range (k + 1),
            ((k.choose j : ℚ) * (-1) ^ (k - j) * liCoeffC1 m k) * x ^ j := by
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          refine sum_subset (range_mono (by have := mem_range.mp hk; omega)) fun j _ hj => ?_
          simp [Nat.choose_eq_zero_of_lt (show k < j by simp only [mem_range] at hj; omega)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [liCoeffD1, sum_mul]
      symm
      refine sum_subset (fun k hk => mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)) ?_
      intro k hk hk'
      rw [mem_range] at hk
      rw [mem_Icc] at hk'
      simp [Nat.choose_eq_zero_of_lt (show k < j by omega)]

private theorem sum_signed_powers (m : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Ico k (n + 1), (-1 : ℚ) ^ (i - 1) * (i : ℚ) ^ m =
      (-1 : ℚ) ^ (n - 1) * altPoly m n + (-1 : ℚ) ^ (k - 1) * altPoly m (k - 1) := by
  let F (i : ℕ) := -((-1 : ℚ) ^ (i - 1) * altPoly m (i - 1))
  have hF (i : ℕ) (hi : 1 ≤ i) : F (i + 1) = (-1 : ℚ) ^ (i - 1) * altPoly m i := by
    simp only [F, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    conv_lhs => arg 1; lhs; rw [← Nat.sub_add_cancel hi, pow_succ]
    ring
  rw [← sub_neg_eq_add, ← hF n (by omega)]
  change _ = F (n + 1) - F k
  rw [← sum_Ico_sub F (by omega : k ≤ n + 1)]
  refine sum_congr rfl fun i hi => ?_
  rw [hF i (hk.trans (mem_Ico.mp hi).1), ← altPoly_add m (i : ℚ)]
  unfold F
  ring

private theorem ordinary_constant (m : ℕ) : liCoeffD m 0 = -((0 : ℚ) ^ m) := by
  have h : powerSum m (-1) = liCoeffD m 0 := by
    simpa [zero_pow_eq] using powerSum_shift m (m + 2) (by omega) 0
  rw [← h, powerSum, ← sum_range_reflect]
  have hterm (i : ℕ) (hi : i ∈ range (m + 1)) :
      powerCoeff m (m + 1 - 1 - i + 1) * (-1 : ℚ) ^ (m + 1 - 1 - i + 1) =
        (-1 : ℚ) ^ (m + 1) / (m + 1) * ((m + 1).choose i * bernoulli i) := by
    have hi' := mem_range.mp hi
    rw [powerCoeff_of_le (by omega) (by omega), show m + 1 - (m + 1 - 1 - i + 1) = i by omega,
      bernoulli'_eq_bernoulli, mul_assoc _ ((-1 : ℚ) ^ i * _), mul_right_comm ((-1 : ℚ) ^ i),
      ← pow_add, show i + (m + 1 - 1 - i + 1) = m + 1 by omega]
    push_cast
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_bernoulli]
  cases m <;> simp

-- We pad both variables to a square. `A l j` multiplies the l-th power of the
-- upper endpoint and the j-th power of the lower endpoint.
private abbrev Table := ℕ → ℕ → ℚ

private def Supported (A : Table) (N : ℕ) := ∀ l j, N ≤ l + j → A l j = 0

private def evalTable (D : ℕ) (A : Table) (x y : ℚ) :=
  ∑ j ∈ range (D + 1), ∑ l ∈ range (D + 1), A l j * x ^ l * y ^ j

private def upperPart (D : ℕ) (A c : Table) (l j : ℕ) :=
  ∑ i ∈ range (D + 1), A i j * c i l

private def lowerPart (D : ℕ) (A d : Table) (j : ℕ) :=
  ∑ l ∈ range (D + 1), ∑ t ∈ range (D + 1),
    if t ≤ j then A l t * d l (j - t) else 0

private theorem lowerPart_eval (D : ℕ) (A d : Table) (y : ℚ)
    (hz : ∀ l t u, D < t + u → A l t * d l u = 0) :
    ∑ j ∈ range (D + 1), lowerPart D A d j * y ^ j =
      ∑ t ∈ range (D + 1), ∑ l ∈ range (D + 1),
        A l t * (∑ u ∈ range (D + 1), d l u * y ^ u) * y ^ t := by
  simp only [lowerPart, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ j ∈ Ico t (D + 1), (A l t * d l (j - t)) * y ^ j := by
      symm
      trans ∑ j ∈ Ico t (D + 1), (if t ≤ j then A l t * d l (j - t) else 0) * y ^ j
      · exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_Ico.mp hj).1]
      refine sum_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) ?_
      intro j hj hj'
      rw [mem_range] at hj
      rw [mem_Ico] at hj'
      rw [ite_eq_right (by omega), zero_mul]
    _ = _ := by
      rw [sum_Ico_eq_sum_range, mul_sum, sum_mul]
      simp only [Nat.add_sub_cancel_left, pow_add]
      refine (sum_congr rfl fun u _ => show A l t * d l u * (y ^ t * y ^ u) =
        A l t * (d l u * y ^ u) * y ^ t by ring).trans ?_
      refine sum_subset (range_mono (by omega)) fun u _ hu => ?_
      rw [← mul_assoc, hz l t u (by simp only [mem_range] at hu; omega), zero_mul, zero_mul]

private theorem evalTable_step (D k n : ℕ) (A c d : Table) (w : ℕ → ℚ) (a b : ℚ)
    (hz : ∀ l t u, D < t + u → A l t * d l u = 0)
    (he : ∀ l t, A l t ≠ 0 → (∑ i ∈ Ico k (n + 1), w i * (i : ℚ) ^ l) =
      a * (∑ u ∈ range (D + 1), c l u * (n : ℚ) ^ u) +
      b * (∑ u ∈ range (D + 1), d l u * (k : ℚ) ^ u)) :
    ∑ i ∈ Ico k (n + 1), w i * evalTable D A i k =
      a * evalTable D (upperPart D A c) n k +
      b * ∑ j ∈ range (D + 1), lowerPart D A d j * (k : ℚ) ^ j := by
  rw [lowerPart_eval D A d k hz]
  simp only [evalTable, upperPart, sum_mul, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : A l t = 0
  · simp [h]
  have e := congrArg (fun z => A l t * z * (k : ℚ) ^ t) (he l t h)
  simp only [mul_add, add_mul, mul_sum, sum_mul] at e
  refine Eq.trans (sum_congr rfl fun i _ => show w i * (A l t * (i : ℚ) ^ l * (k : ℚ) ^ t) =
    A l t * (w i * (i : ℚ) ^ l) * (k : ℚ) ^ t by ring) (e.trans ?_)
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

private theorem lowerPart_split {D N e : ℕ} (A d : Table) (hN : N ≤ D + 1)
    (hA : Supported A N) (hd : ∀ l u, l + e < u → d l u = 0) (j : ℕ) (hj : j ≤ D) :
    lowerPart D A d j =
      (∑ l ∈ range N, ∑ t ∈ range (N - l),
        if t < j ∧ j - t ≤ l + e then A l t * d l (j - t) else 0) +
      ∑ l ∈ range (D + 1), A l j * d l 0 := by
  let f (l t : ℕ) := if t < j ∧ j - t ≤ l + e then A l t * d l (j - t) else 0
  have pad : (∑ l ∈ range N, ∑ t ∈ range (N - l), f l t) =
      ∑ l ∈ range (D + 1), ∑ t ∈ range (D + 1), f l t := by
    have hz (l t : ℕ) (h : N ≤ l + t) : f l t = 0 := by simp [f, hA l t h]
    calc
      _ = ∑ l ∈ range N, ∑ t ∈ range (D + 1), f l t := by
        refine sum_congr rfl fun l _ => sum_subset (range_mono (by omega)) ?_
        exact fun t _ ht => hz l t (by simp only [mem_range] at ht; omega)
      _ = _ := by
        refine sum_subset (range_mono hN) fun l _ hl => sum_eq_zero fun t _ => ?_
        exact hz l t (by simp only [mem_range] at hl; omega)
  rw [lowerPart, pad, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have diag : (∑ t ∈ range (D + 1), if t = j then A l j * d l 0 else 0) = A l j * d l 0 := by
    simp [hj]
  rw [← diag, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold f
  by_cases h : t = j
  · simp [h]
  by_cases he : j - t ≤ l + e
  · simp [h, he, le_iff_lt_or_eq]
  · simp [h, he, hd l _ (by omega : l + e < j - t)]

private theorem upper_alt {D G : ℕ} {A : Table} (hG : G ≤ D) (hA : Supported A (G + 1))
    (m j : ℕ) :
    (if 1 ≤ m ∧ m ≤ G ∧ j ≤ G - m then ∑ l ∈ Icc m G, A l j * liCoeffC1 l m
     else if m = 0 ∧ j ≤ G then ∑ l ∈ range (G - j + 1), A l j * liCoeffC1 l 0
     else 0) = upperPart D A liCoeffC1 m j := by
  unfold upperPart
  have hz (l : ℕ) (h : l < m ∨ G < l + j) : A l j * liCoeffC1 l m = 0 := by
    rcases h with h | h
    · simp [liCoeffC1, not_le.mpr h]
    · rw [hA l j h, zero_mul]
  split_ifs with h h'
  · refine sum_subset (fun l hl => mem_range.mpr (by have := (mem_Icc.mp hl).2; omega)) ?_
    exact fun l _ hl => hz l (by rw [mem_Icc] at hl; omega)
  · obtain ⟨rfl, _⟩ := h'
    refine sum_subset (range_mono (by omega)) ?_
    exact fun l _ hl => hz l (by simp only [mem_range] at hl; omega)
  · exact (sum_eq_zero fun l _ => hz l (by omega)).symm

private theorem upper_ord {D : ℕ} {B : Table} (hB : Supported B D) (m j : ℕ) (hm : m ≠ 0) :
    (if 1 ≤ m ∧ m ≤ D ∧ j ≤ D - m then ∑ l ∈ Icc (m - 1) (D - 1), B l j * liCoeffC l m
     else 0) = upperPart D B powerCoeff m j := by
  have hp (l : ℕ) : powerCoeff l m = liCoeffC l m := by simp [powerCoeff, show 1 ≤ m by omega]
  simp only [upperPart, hp]
  have hz (l : ℕ) (h : l + 1 < m ∨ D ≤ l + j) : B l j * liCoeffC l m = 0 := by
    rcases h with h | h
    · simp [liCoeffC, not_le.mpr h]
    · rw [hB l j h, zero_mul]
  split
  · refine sum_subset (fun l hl => mem_range.mpr (by have := (mem_Icc.mp hl).2; omega)) ?_
    exact fun l _ hl => hz l (by rw [mem_Icc] at hl; omega)
  · exact (sum_eq_zero fun l _ => hz l (by omega)).symm

private theorem lower_alt {D G : ℕ} {A : Table} (hG : G ≤ D) (hA : Supported A (G + 1))
    (j : ℕ) (hj : j ≤ D) : lowerPart D A liCoeffD1 j =
      (∑ l ∈ range (G + 1), ∑ t ∈ range (G - l + 1),
        if t < j ∧ j - t ≤ l then A l t * liCoeffD1 l (j - t) else 0) +
      ∑ l ∈ range (G - j + 1), A l j * liCoeffD1 l 0 := by
  rw [lowerPart_split (e := 0) A liCoeffD1 (by omega) hA
    (fun l u h => by simp [liCoeffD1, Icc_eq_empty_of_lt (show l < u by omega)]) j hj]
  congr 1
  · exact sum_congr rfl fun l hl => by rw [show G + 1 - l = G - l + 1 by
      have := mem_range.mp hl; omega]; simp
  · symm
    refine sum_subset (range_mono (by omega)) fun l _ hl => ?_
    rw [hA l j (by simp only [mem_range] at hl; omega), zero_mul]

private theorem lower_ord {D : ℕ} {B : Table} (hB : Supported B D) (j : ℕ) (hj : j ≤ D) :
    lowerPart D B liCoeffD j =
      (∑ l ∈ range D, ∑ t ∈ range (D - l),
        if t < j ∧ j - t ≤ l + 1 then B l t * liCoeffD l (j - t) else 0) - B 0 j := by
  rw [lowerPart_split (e := 1) B liCoeffD (by omega) hB
    (fun _ _ h => liCoeffD_zero_of_lt h) j hj, sub_eq_add_neg]
  simp [ordinary_constant, zero_pow_eq]

private def row (r c : ℕ) : Table := fun l j => liCoeffB1 (r + 1) l j c

private theorem row_support (r c : ℕ) : Supported (row r c) (r / 2 + 1) := by
  intro l j h
  cases r with
  | zero => simp [row, liCoeffB1]; omega
  | succ r =>
    simp only [row, liCoeffB1]
    split_ifs <;> first | rfl | omega

private theorem row_three_support (r : ℕ) (h : r % 2 = 0) : Supported (row r 3) (r / 2) := by
  intro l j hj
  cases r with
  | zero => simp [row, liCoeffB1]
  | succ r =>
    simp only [row, liCoeffB1, ite_eq_right (show ¬ r % 2 = 0 by omega)]
    split_ifs <;> first | rfl | omega

private theorem row_inactive (r c : ℕ)
    (h : (r % 2 = 0 ∧ c < 2) ∨ (r % 2 ≠ 0 ∧ 2 ≤ c)) : row r c = 0 := by
  funext l j
  change liCoeffB1 (r + 1) l j c = 0
  cases r <;> rw [liCoeffB1] <;> split_ifs <;> first | rfl | omega

-- The lower endpoints contribute only to degree zero in the upper variable.
private def boundaryPart (D : ℕ) (A B : Table) (l j : ℕ) :=
  if l = 0 then lowerPart D A liCoeffD1 j - lowerPart D B liCoeffD j
  else upperPart D B powerCoeff l j

private theorem step_even (r : ℕ) (h : r % 2 = 0) :
    row (r + 1) 0 = upperPart (r / 2) (row r 2) liCoeffC1 ∧
    ∀ l j, j ≤ r / 2 → row (r + 1) 1 l j = boundaryPart (r / 2) (row r 2) (row r 3) l j := by
  have hA := row_support r 2
  have hB := row_three_support r h
  constructor
  · funext l j
    simp only [row, liCoeffB1, h, ↓reduceIte]
    exact upper_alt le_rfl hA l j
  intro l j hj
  by_cases hl : l = 0
  · subst l
    rw [boundaryPart, ite_eq_left rfl, lower_alt le_rfl hA j hj, lower_ord hB j hj]
    simp [row, liCoeffB1, h, hj]
    ring
  · rw [boundaryPart, ite_eq_right hl, ← upper_ord hB l j hl]
    simp [row, liCoeffB1, h, hl]

private theorem step_odd (r : ℕ) (h : r % 2 ≠ 0) :
    row (r + 1) 3 = upperPart (r / 2 + 1) (row r 1) liCoeffC1 ∧
    ∀ l j, j ≤ r / 2 + 1 →
      row (r + 1) 2 l j = boundaryPart (r / 2 + 1) (row r 1) (row r 0) l j := by
  have hA := row_support r 1
  have hB := row_support r 0
  constructor
  · funext l j
    simp only [row, liCoeffB1, h, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide]
    exact upper_alt (Nat.le_succ _) hA l j
  intro l j hj
  by_cases hl : l = 0
  · subst l
    rw [boundaryPart, ite_eq_left rfl, lower_alt (Nat.le_succ _) hA j hj, lower_ord hB j hj]
    have he (f : ℕ → ℕ → ℚ) : (∑ l ∈ range (r / 2 + 1), ∑ t ∈ range (r / 2 + 1 - l), f l t) =
        ∑ l ∈ range (r / 2 + 1), ∑ t ∈ range (r / 2 - l + 1), f l t := by
      refine sum_congr rfl fun l hl => ?_
      rw [show r / 2 + 1 - l = r / 2 - l + 1 by have := mem_range.mp hl; omega]
    rw [he]
    simp [row, liCoeffB1, h, hj]
    ring
  · rw [boundaryPart, ite_eq_right hl, ← upper_ord hB l j hl]
    simp [row, liCoeffB1, h, hl]

private def eps (i : ℕ) : ℚ := (-1) ^ (i - 1)

private theorem eps_sq (i : ℕ) : eps i * eps i = 1 := by
  rw [eps, ← mul_pow]; norm_num

private theorem boundary_eval (D : ℕ) (A B V : Table) (x y : ℚ)
    (hV : ∀ l j, j ≤ D → V l j = boundaryPart D A B l j) :
    evalTable D V x y = evalTable D (upperPart D B powerCoeff) x y +
      (∑ j ∈ range (D + 1), lowerPart D A liCoeffD1 j * y ^ j) -
      ∑ j ∈ range (D + 1), lowerPart D B liCoeffD j * y ^ j := by
  rw [evalTable, evalTable, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ D := by simpa using hj
  rw [sum_range_succ', sum_range_succ' (fun l => upperPart D B powerCoeff l j * x ^ l * y ^ j)]
  have h0 : upperPart D B powerCoeff 0 j = 0 := by simp [upperPart, powerCoeff]
  simp only [fun l => hV l j hj', boundaryPart, Nat.succ_ne_zero, ↓reduceIte, h0, pow_zero]
  ring

private theorem combine_step {D k n : ℕ} {A B U V : Table} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : Supported A (D + 1)) (hb : Supported B D)
    (hu : U = upperPart D A liCoeffC1)
    (hv : ∀ l j, j ≤ D → V l j = boundaryPart D A B l j) :
    ∑ i ∈ Ico k (n + 1), (eps i * evalTable D A i k + eps k * evalTable D B i k) =
      eps n * evalTable D U n k + eps k * evalTable D V n k := by
  have ea := evalTable_step D k n A liCoeffC1 liCoeffD1 eps (eps n) (eps k)
  have eb := evalTable_step D k n B powerCoeff liCoeffD (fun _ => 1) 1 (-1)
  have za : ∀ l t u, D < t + u → A l t * liCoeffD1 l u = 0 := by
    intro l t u h
    by_cases ht : D < l + t
    · rw [ha l t ht, zero_mul]
    · simp [liCoeffD1, Icc_eq_empty_of_lt (show l < u by omega)]
  have zb : ∀ l t u, D < t + u → B l t * liCoeffD l u = 0 := by
    intro l t u h
    by_cases ht : D ≤ l + t
    · rw [hb l t ht, zero_mul]
    · rw [liCoeffD_zero_of_lt (by omega : l + 1 < u), mul_zero]
  specialize ea za (by
    intro l t h
    have hl : l < D + 1 := by by_contra! hh; exact h (ha l t (by omega))
    rw [← altPoly_expand l _ hl, ← altPoly_shift l _ hl]
    exact sum_signed_powers l hk hkn)
  specialize eb zb (by
    intro l t h
    have hl : l + 1 < D + 1 := by by_contra! hh; exact h (hb l t (by omega))
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [sum_power_interval l hk hkn, powerSum_shift l _ hl, powerSum_expand l _ hl]
    congr 1
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ D + 1 by omega)]
    simp [powerCoeff])
  simp only [one_mul] at eb
  rw [sum_add_distrib, ea, ← mul_sum, eb, hu, boundary_eval D A B V _ _ hv]
  ring

private def signedKernel (r n k : ℕ) :=
  eps n * evalTable (r / 2) (row r 0) n k + eps k * evalTable (r / 2) (row r 1) n k +
    evalTable (r / 2) (row r 2) n k + eps n * eps k * evalTable (r / 2) (row r 3) n k

private theorem evalTable_pad {D R : ℕ} (h : D ≤ R) {A : Table} (ha : Supported A (D + 1))
    (x y : ℚ) : evalTable D A x y = evalTable R A x y := by
  unfold evalTable
  calc
    _ = ∑ j ∈ range (D + 1), ∑ l ∈ range (R + 1), A l j * x ^ l * y ^ j := by
      refine sum_congr rfl fun j _ => sum_subset (range_mono (by omega)) ?_
      intro l _ hl
      rw [ha l j (by simp only [mem_range] at hl; omega), zero_mul, zero_mul]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) fun j _ hj => sum_eq_zero fun l _ => ?_
      rw [ha l j (by simp only [mem_range] at hj; omega), zero_mul, zero_mul]

private theorem kernel_even {r : ℕ} (h : r % 2 = 0) (n k : ℕ) :
    signedKernel r n k = evalTable (r / 2) (row r 2) n k +
      eps n * eps k * evalTable (r / 2) (row r 3) n k := by
  simp [signedKernel, row_inactive r 0 (by omega), row_inactive r 1 (by omega), evalTable]

private theorem kernel_odd {r : ℕ} (h : r % 2 ≠ 0) (n k : ℕ) :
    signedKernel r n k = eps n * evalTable (r / 2) (row r 0) n k +
      eps k * evalTable (r / 2) (row r 1) n k := by
  simp [signedKernel, row_inactive r 2 (by omega), row_inactive r 3 (by omega), evalTable]

private theorem signedKernel_step (r : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Ico k (n + 1), eps i * signedKernel r i k = signedKernel (r + 1) n k := by
  by_cases h : r % 2 = 0
  · obtain ⟨hu, hv⟩ := step_even r h
    rw [kernel_odd (by omega : (r + 1) % 2 ≠ 0), show (r + 1) / 2 = r / 2 by omega,
      ← combine_step hk hkn (row_support r 2) (row_three_support r h) hu hv]
    refine sum_congr rfl fun i _ => ?_
    rw [kernel_even h, mul_add, ← mul_assoc, ← mul_assoc, eps_sq, one_mul]
  · obtain ⟨hu, hv⟩ := step_odd r h
    have ha : Supported (row r 1) (r / 2 + 1 + 1) := fun l j hl => row_support r 1 l j (by omega)
    have e := combine_step hk hkn ha (row_support r 0) hu hv
    have pad (c i : ℕ) := evalTable_pad (Nat.le_succ _) (row_support r c) i k
    rw [kernel_even (by omega : (r + 1) % 2 = 0), show (r + 1) / 2 = r / 2 + 1 by omega]
    calc
      _ = eps k * ∑ i ∈ Ico k (n + 1), (eps i * evalTable (r / 2 + 1) (row r 1) i k +
          eps k * evalTable (r / 2 + 1) (row r 0) i k) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [kernel_odd h, pad 0, pad 1, mul_add, ← mul_assoc, eps_sq, mul_add (eps k),
          ← mul_assoc (eps k) (eps k), eps_sq]
        ring
      _ = _ := by rw [e, mul_add, ← mul_assoc (eps k) (eps k), eps_sq]; ring

private theorem signed_iterated_kernel (b : ℕ → ℝ) (r n : ℕ) :
    signedIteratedPartialSum true (fun i => ∑ k ∈ Ico 1 (i + 1), b k) (r + 1) n =
      ∑ k ∈ Ico 1 (n + 1), (signedKernel r n k : ℝ) * b k := by
  induction r generalizing n with
  | zero => simp [signedIteratedPartialSum_one, signedKernel, evalTable, row, liCoeffB1]
  | succ r ih =>
    rw [signedIteratedPartialSum_succ]
    simp only [↓reduceIte, ih, ← Ico_add_one_right_eq_Icc, mul_sum]
    rw [← sum_Ico_Ico_comm 1 (n + 1) (fun k i =>
      (-1 : ℝ) ^ (i - 1) * ((signedKernel r i k : ℝ) * b k))]
    refine sum_congr rfl fun k hk => ?_
    rw [← signedKernel_step r (mem_Ico.mp hk).1 (by have := (mem_Ico.mp hk).2; omega)]
    simp [Rat.cast_sum, eps, sum_mul, mul_assoc]

private theorem cast_signedKernel (r n k : ℕ) :
    (signedKernel r n k : ℝ) = ∑ m ∈ range (r / 2 + 1), ∑ j ∈ range (r / 2 - m + 1),
      ((liCoeffB1 (r + 1) j m 0 : ℝ) * (-1) ^ (n - 1) +
        (liCoeffB1 (r + 1) j m 1 : ℝ) * (-1) ^ (k - 1) +
        (liCoeffB1 (r + 1) j m 2 : ℝ) +
        (liCoeffB1 (r + 1) j m 3 : ℝ) * (-1) ^ (n - 1) * (-1) ^ (k - 1)) *
        (n : ℝ) ^ j * (k : ℝ) ^ m := by
  simp only [signedKernel, evalTable, eps, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_sum, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  symm
  trans ∑ j ∈ range (r / 2 - m + 1),
    ((-1 : ℝ) ^ (n - 1) * ((row r 0 j m : ℝ) * n ^ j * k ^ m) +
      (-1) ^ (k - 1) * ((row r 1 j m : ℝ) * n ^ j * k ^ m) +
      (row r 2 j m : ℝ) * n ^ j * k ^ m +
      (-1) ^ (n - 1) * (-1) ^ (k - 1) * ((row r 3 j m : ℝ) * n ^ j * k ^ m))
  · exact sum_congr rfl fun _ _ => by unfold row; ring
  · refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    have hz (c : ℕ) := row_support r c j m (by simp only [mem_range] at hj; omega)
    simp [hz]

/-- **Explicit formulas for type I and type III alternating hyperharmonic numbers.** For real $s$
write $H_n^{(s)} = \sum_{i=1}^{n} 1/i^s$ and $\overline{H}_n^{(s)} = \sum_{i=1}^{n} (-1)^{i-1}/i^s$
for the generalized and the alternating generalized harmonic numbers. For a natural number $p$,
the type I and type III generalized alternating hyperharmonic numbers are
$H_n^{(p,1,1)} = H_n^{(p)}$, $H_n^{(p,1,3)} = \overline{H}_n^{(p)}$ and, for $i = 1, 3$,
$H_n^{(p,r+1,i)} = \sum_{k=1}^{n} (-1)^{k-1} H_k^{(p,r,i)}$. Let $b_1(r, j, m, k)$ for
$k = 0, 1, 2, 3$ be Li's rational coefficients. Then for all natural numbers $r, n, p \ge 1$,
with $g = \lfloor (r-1)/2 \rfloor$ and $\varepsilon_n = (-1)^{n-1}$,
$$
H_n^{(p,r,1)} = \sum_{m=0}^{g} \sum_{j=0}^{g-m} \bigl(b_1(r,j,m,0)\,\varepsilon_n H_n^{(p-m)} +
b_1(r,j,m,1)\,\overline{H}_n^{(p-m)} + b_1(r,j,m,2)\,H_n^{(p-m)} +
b_1(r,j,m,3)\,\varepsilon_n \overline{H}_n^{(p-m)}\bigr)\, n^j
$$
and
$$
H_n^{(p,r,3)} = \sum_{m=0}^{g} \sum_{j=0}^{g-m} \bigl(b_1(r,j,m,0)\,\varepsilon_n
\overline{H}_n^{(p-m)} + b_1(r,j,m,1)\,H_n^{(p-m)} + b_1(r,j,m,2)\,\overline{H}_n^{(p-m)} +
b_1(r,j,m,3)\,\varepsilon_n H_n^{(p-m)}\bigr)\, n^j,
$$
where the index $p - m$ is a real number and may be negative.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Lemma 6 (`jis-2024-24.4.1-lem-6`). -/
public theorem alternatingHyperharmonic_typeI_typeIII_eq_sum {r n p : ℕ} (hr : 1 ≤ r)
    (hn : 1 ≤ n) (hp : 1 ≤ p) :
    let H := fun m : ℕ => generalizedHarmonic ((p : ℝ) - m) n
    let Hb := fun m : ℕ => alternatingGeneralizedHarmonic ((p : ℝ) - m) n
    let s : ℝ := (-1) ^ (n - 1)
    signedIteratedPartialSum true (generalizedHarmonic p) r n =
        ∑ m ∈ range ((r - 1) / 2 + 1), ∑ j ∈ range ((r - 1) / 2 - m + 1),
          ((liCoeffB1 r j m 0 : ℝ) * s * H m + (liCoeffB1 r j m 1 : ℝ) * Hb m +
            (liCoeffB1 r j m 2 : ℝ) * H m + (liCoeffB1 r j m 3 : ℝ) * s * Hb m) * (n : ℝ) ^ j ∧
      signedIteratedPartialSum true (alternatingGeneralizedHarmonic p) r n =
        ∑ m ∈ range ((r - 1) / 2 + 1), ∑ j ∈ range ((r - 1) / 2 - m + 1),
          ((liCoeffB1 r j m 0 : ℝ) * s * Hb m + (liCoeffB1 r j m 1 : ℝ) * H m +
            (liCoeffB1 r j m 2 : ℝ) * Hb m + (liCoeffB1 r j m 3 : ℝ) * s * H m) * (n : ℝ) ^ j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hH (s : ℝ) : generalizedHarmonic s = fun i =>
      ∑ k ∈ Ico (1 : ℕ) (i + 1), ((k : ℝ) ^ s)⁻¹ := by
    funext i
    rw [generalizedHarmonic, Ico_add_one_right_eq_Icc]
  have hHb (s : ℝ) : alternatingGeneralizedHarmonic s = fun i =>
      ∑ k ∈ Ico (1 : ℕ) (i + 1), (-1 : ℝ) ^ (k - 1) * ((k : ℝ) ^ s)⁻¹ := by
    funext i
    rw [alternatingGeneralizedHarmonic, Ico_add_one_right_eq_Icc]
  simp only [Nat.succ_sub_one, hH, hHb, signed_iterated_kernel, cast_signedKernel, sum_mul]
  constructor <;> rw [sum_comm] <;> refine sum_congr rfl fun m _ => ?_
  all_goals
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from (mem_Ico.mp hk).1)
    rw [Real.rpow_sub hk']
    simp only [Real.rpow_natCast, inv_div]
  · ring
  · have hs : (-1 : ℝ) ^ (k - 1) * (-1) ^ (k - 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((liCoeffB1 (r + 1) j m 1 : ℝ) +
      (liCoeffB1 (r + 1) j m 3 : ℝ) * (-1) ^ n) * ((n + 1 : ℕ) : ℝ) ^ j *
      (k : ℝ) ^ m * ((k : ℝ) ^ p.succ)⁻¹ * hs

end MetaMathlibExt
