/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials
import Mathlib.Algebra.Group.ForwardDiff
import MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms

/-!
# Symbolic recurrence for Carlitz-type sequences

For real `q > 0` with `q ≠ 1`, suppose a Carlitz-type sequence `T` has coefficients `a k` with
`[k + r]_q * a k = P(k)` for a real polynomial `P` and a natural number `r`. The alternating sum
for `q^r * T n 1 - T n 0` is proportional to the `n`-th forward difference of `P` at zero, so
it vanishes when `P.natDegree < n`. Expanding `T n 1` in the values at zero gives the recurrence.
The product condition includes `r = 0`, in which case `P(0) = 0` and `a 0` is unrestricted.

For `r > 0` and `d ≤ r`, coefficients given by the scaled falling factorial divided by
`[k + r - d]_q` give a finite power sum for `n ≥ d`. The weighted forward difference cancels the
bracket wherever the falling factorial is nonzero, and the finite sum telescopes. The formula
also holds for `N = 0`, when the sum and the endpoint difference both vanish.

## References

* Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
  Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, pp. 1–29,
  Theorem 2.5 (statement p. 11, proof pp. 11–12), Theorem 2.4 (pp. 10–11), Theorem 2.1 (pp. 5–8)
  and Eq. (1.3) (p. 3).
  https://math.colgate.edu/~integers/aa85/aa85.pdf
* `MetaMathlibExt.sum_qpow_mul_qBracket_pow` in
  `MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomials` proves Theorem 2.3 (pp. 9–10);
  its weighted-difference and telescoping argument is used here.
* `MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms` supplies the binomial expansion
  `MetaMathlibExt.IsCarlitzTypeWith.sum_choose_eval_zero`.
-/

namespace MetaMathlibExt

open Finset fwdDiff

/-- **Symbolic recurrence for Carlitz-type sequences.** Let $q > 0$ with $q \ne 1$, write
$[x] = (q^x - 1)/(q - 1)$, let $r$ be a natural number, let $P$ be a real polynomial and let
$(a_k)$ be a real sequence with $[k + r]\, a_k = P(k)$ for every natural number $k$. If $(T_n)$ is
a Carlitz-type sequence with associated sequence $(a_k)$ and $t_n = T_n(0)$, then for every natural
number $n$ greater than the degree of $P$ (taken to be $0$ when $P = 0$),
$q^r \sum_{j=0}^{n} \binom{n}{j} q^j t_j = t_n$, which in umbral notation reads
$q^r (q t + 1)^n = t^n$.

The hypothesis $[k + r]\, a_k = P(k)$ encodes $a_k = P(k)/[k + r]$; for $r = 0$ it forces
$P(0) = 0$ and leaves $a_0$ free.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.5
(`integers-2026-A85-thm-2-5`). -/
public theorem carlitzType_symbolic_recurrence (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r : ℕ) (P : Polynomial ℝ) (a : ℕ → ℝ)
    (ha : ∀ k : ℕ, qBracket q ((k + r : ℕ) : ℝ) * a k = P.eval (k : ℝ))
    (T : ℕ → ℝ → ℝ) (hT : IsCarlitzTypeWith q T a) (n : ℕ) (hn : P.natDegree < n) :
    q ^ r * ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * T j 0 = T n 0 := by
  have hzero : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
      P.eval (k : ℝ) = 0 := by
    have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) hn) (0 : ℝ)
    simpa [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul] using h
  have hcoeff (k : ℕ) : (q ^ (k + r) - 1) * a k = (q - 1) * P.eval (k : ℝ) := by
    rw [← ha k, qBracket, Real.rpow_natCast]
    field_simp [sub_ne_zero.mpr hq1]
  have hdiff : q ^ r * T n 1 - T n 0 = 0 := by
    calc
      _ = ((q - 1) ^ n)⁻¹ * ((q - 1) * ∑ k ∈ range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * P.eval (k : ℝ)) := by
        rw [hT n 1, hT n 0, mul_left_comm (q ^ r), ← mul_sub]
        congr 1
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [mul_one, mul_zero, Real.rpow_zero, Real.rpow_natCast]
        have hk := hcoeff k
        rw [pow_add] at hk
        linear_combination ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) * hk
      _ = 0 := by rw [hzero, mul_zero, mul_zero]
  rw [hT.sum_choose_eval_zero hq0 n 1, qBracket_one hq1] at hdiff
  simpa only [one_pow, mul_one, Real.rpow_natCast, mul_right_comm, sub_eq_zero] using hdiff

/-- **Sums of $q^{rk} [k]^{n-d}$ via Carlitz-type sequences.** Let $q > 0$ with $q \ne 1$, let
$[x] = (q^x - 1)/(q - 1)$, and let $r$, $d$ and $n$ be natural numbers with $r \ge 1$, $d \le r$
and $d \le n$. Write $(k)_d = k(k-1)\cdots(k-d+1)$ for the falling factorial (with $(k)_0 = 1$).
Let $T_m(x)$ ($m \in \mathbb{N}$, $x \in \mathbb{R}$) be the Carlitz-type sequence with associated
sequence $a_k = (q - 1)^{d-1} (k)_d / [k + r - d]$, that is,
$$T_m(x) = (q - 1)^{-m} \sum_{k=0}^{m} (-1)^{m-k} \binom{m}{k} a_k q^{kx}$$
for all $m$ and all real $x$. Then for every natural number $N$,
$$\sum_{k=0}^{N-1} q^{rk} [k]^{n-d} = \frac{q^{(r-d)N} T_n(N) - T_n(0)}{(n)_d},$$
where $0^0 = 1$.

Source: Bakir Farhi, *q-Analogues of Sums of Consecutive Powers of Natural Numbers and Extended
Carlitz q-Bernoulli Numbers and Polynomials*, INTEGERS 26 (2026), Article A85, Theorem 2.4
(`integers-2026-A85-thm-2-4`). -/
public theorem sum_qpow_mul_qBracket_pow_sub (q : ℝ) (hq0 : 0 < q) (hq1 : q ≠ 1)
    (r d n N : ℕ) (hr : 0 < r) (hdr : d ≤ r) (hdn : d ≤ n) (T : ℕ → ℝ → ℝ)
    (hT : IsCarlitzTypeWith q T fun k =>
      (q - 1) ^ ((d : ℤ) - 1) * (k.descFactorial d : ℝ) / qBracket q ((k + r - d : ℕ) : ℝ)) :
    ∑ k ∈ range N, q ^ (r * k) * qBracket q k ^ (n - d) =
      (q ^ ((r - d) * N) * T n N - T n 0) / (n.descFactorial d : ℝ) := by
  let a (i : ℕ) : ℝ :=
    (q - 1) ^ ((d : ℤ) - 1) * (i.descFactorial d : ℝ) / qBracket q ((i + r - d : ℕ) : ℝ)
  change IsCarlitzTypeWith q T a at hT
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hcoeff (i : ℕ) : a i * (q ^ (i + (r - d)) - 1) =
      (q - 1) ^ d * (i.descFactorial d : ℝ) := by
    by_cases hi : i < d
    · simp [a, Nat.descFactorial_eq_zero_iff_lt.mpr hi]
    have hpow : q ^ (i + (r - d)) ≠ 1 := fun h =>
      hq1 ((pow_eq_one_iff_of_nonneg hq0.le (by omega)).mp h)
    have hz : (q - 1) ^ ((d : ℤ) - 1) * (q - 1) = (q - 1) ^ d := by
      calc
        _ = (q - 1) ^ ((d : ℤ) - 1) * (q - 1) ^ (1 : ℤ) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ hq, sub_add_cancel, zpow_natCast]
    dsimp only [a]
    rw [show i + r - d = i + (r - d) by omega, qBracket, Real.rpow_natCast, ← hz]
    field_simp [hq, sub_ne_zero.mpr hpow]
  let f (x : ℝ) (i : ℕ) : ℝ :=
    (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * ((q - 1) ^ d * (i.descFactorial d : ℝ)) *
      q ^ ((i : ℝ) * x)
  have hsplit (x : ℝ) :
      ∑ i ∈ range (n + 1), f x i =
        (q - 1) ^ d * (n.descFactorial d : ℝ) * q ^ ((d : ℝ) * x) *
          ∑ j ∈ range (n - d + 1), (-1 : ℝ) ^ (n - d - j) * ((n - d).choose j : ℝ) *
            q ^ ((j : ℝ) * x) := by
    have hvanish : ∑ i ∈ range d, f x i = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi)]
    rw [show n + 1 = d + (n - d + 1) by omega, sum_range_add, hvanish, zero_add, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hchoose : n.choose (d + j) * (d + j).descFactorial d =
        n.descFactorial d * (n - d).choose j := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_left_comm (n.choose (d + j)),
        Nat.mul_assoc, Nat.choose_mul (Nat.le_add_right d j), Nat.add_sub_cancel_left]
    have hc : (n.choose (d + j) : ℝ) * ((d + j).descFactorial d : ℝ) =
        (n.descFactorial d : ℝ) * ((n - d).choose j : ℝ) := by exact_mod_cast hchoose
    simp only [f, show n - (d + j) = n - d - j by omega,
      Nat.cast_add, add_mul, Real.rpow_add hq0]
    linear_combination ((-1 : ℝ) ^ (n - d - j) * (q - 1) ^ d *
      q ^ ((d : ℝ) * x) * q ^ ((j : ℝ) * x)) * hc
  have hscale : ((q - 1) ^ n)⁻¹ * (q - 1) ^ d = ((q - 1) ^ (n - d))⁻¹ := by
    rw [show (q - 1) ^ n = (q - 1) ^ (n - d) * (q - 1) ^ d by
      rw [← pow_add, Nat.sub_add_cancel hdn]]
    field_simp [hq]
  have hdiff (x : ℝ) : q ^ (r - d) * T n (x + 1) - T n x =
      (n.descFactorial d : ℝ) * q ^ ((d : ℝ) * x) * qBracket q x ^ (n - d) := by
    calc
      _ = ((q - 1) ^ n)⁻¹ * ∑ i ∈ range (n + 1), f x i := by
        rw [hT n (x + 1), hT n x, mul_left_comm (q ^ (r - d)), ← mul_sub, mul_sum,
          ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        simp only [f, mul_add, mul_one, Real.rpow_add hq0, Real.rpow_natCast]
        have hi := hcoeff i
        rw [pow_add] at hi
        linear_combination ((-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * q ^ ((i : ℝ) * x)) * hi
      _ = _ := by
        have hbin := qBracket.isCarlitzTypeWith_pow hq0 (n - d) x
        change qBracket q x ^ (n - d) = _ at hbin
        rw [hsplit x, hbin]
        simp only [mul_one]
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hscale]
        ring
  rw [eq_div_iff (by exact_mod_cast (Nat.descFactorial_pos.mpr hdn).ne')]
  calc
    _ = ∑ k ∈ range N, (q ^ ((r - d) * (k + 1)) * T n (k + 1 : ℕ) -
        q ^ ((r - d) * k) * T n k) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      have hpow : q ^ ((r - d) * k) * q ^ (d * k) = q ^ (r * k) := by
        rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hdr]
      calc
        _ = q ^ ((r - d) * k) * (q ^ (r - d) * T n ((k : ℝ) + 1) - T n k) := by
          rw [hdiff, ← Nat.cast_mul, Real.rpow_natCast, ← hpow]
          ring
        _ = _ := by rw [Nat.cast_succ, Nat.mul_succ, pow_add]; ring
    _ = _ := by simpa using sum_range_sub (fun k : ℕ => q ^ ((r - d) * k) * T n k) N

end MetaMathlibExt
