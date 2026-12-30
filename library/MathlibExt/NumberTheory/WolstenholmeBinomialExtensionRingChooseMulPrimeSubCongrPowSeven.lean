/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.WolstenholmeBinomialCongruence
import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix

/-!
# The seventh-power binomial congruence

For a prime $p \ge 11$, a natural number $k$ and an integer $n$, this module proves the
congruence for $\binom{np}{kp}$ modulo $p^7$. It derives the result from
`ringChoose_mul_prime_sub_congr_sum_d` at order six. The remainder $X$ is either zero, or
$\binom{n}{7} \ne 0$ and $v_p(X) \ge 7 + v_p(\binom{n}{7})$. In particular, $X = 0$ when
$\binom{n}{7} = 0$.

## References

* Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial Coefficients*,
  INTEGERS 26 (2026), Article A32, Proposition 6.
-/

namespace MetaMathlibExt

open Finset in
private lemma sixth_weights (x : ℚ) (r : ℕ → ℚ) :
    (∑ l ∈ Icc 1 6, ∑ j ∈ range (l + 1),
      (-1 : ℚ) ^ (l - j) * Ring.choose (x - j) (l - j) * r j) =
      -r 0 + ∑ j ∈ range 7, Ring.choose (6 - x) (6 - j) * r j := by
  rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  norm_num [sum_insert, sum_range_succ, Ring.choose_eq_smul, smul_eq_mul,
    descPochhammer_succ_right, descPochhammer_zero, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    Polynomial.smeval_one, Nat.factorial]
  simp only [← Polynomial.C_ofNat, Polynomial.smeval_C]
  norm_num [zsmul_eq_mul]
  ring

open Finset in
private lemma sum_d_six (p k : ℕ) (x : ℚ) :
    let b : ℕ → ℕ → ℚ := fun j i => ((j * p).choose (i * p) : ℚ)
    let c : ℕ → ℚ := fun j => ∑ s ∈ Finset.range (j + 1),
      if s ≤ k then b j s * Ring.choose (x - j) (k - s) else 0
    let K : ℚ := k
    ∑ l ∈ Finset.Icc 1 6, Ring.choose x l *
      ∑ j ∈ Finset.range (l + 1), (-1) ^ (l - j) * (l.choose j : ℚ) * c j =
      K * (x - K) / 2 * Ring.choose x k *
        (-(2 * K ^ 4 - 4 * K ^ 3 * x + 11 * K ^ 2 * x ^ 2 - 9 * K * x ^ 3 + 6 * x ^ 4 -
              105 * K ^ 2 * x + 105 * K * x ^ 2 - 105 * x ^ 3 + 350 * K ^ 2 - 350 * x * K +
              700 * x ^ 2 - 2205 * x + 3248) / 360 +
          (6 - x) * (5 - x) * (4 - x) * (3 - x) / 24 * b 2 1 +
          (x - 2) * (6 - x) * (5 - x) * (4 - x) / 18 * b 3 1 +
          (6 - x) * (5 - x) * (2 * K ^ 2 - 2 * K * x + x ^ 2 - 3 * x + 4) / 24 * b 4 1 +
          (x - K - 1) * (K - 1) * (6 - x) * (5 - x) / 24 * b 4 2 +
          (4 - x) * (x - 6) * (3 * K ^ 2 - 3 * K * x + x ^ 2 - 2 * x + 3) / 60 * b 5 1 +
          (-x + K + 1) * (K - 1) * (x - 4) * (x - 6) / 60 * b 5 2 +
          (2 * K ^ 4 - 4 * K ^ 3 * x + 6 * K ^ 2 * x ^ 2 - 4 * K * x ^ 3 + x ^ 4 -
              30 * K ^ 2 * x + 30 * K * x ^ 2 - 10 * x ^ 3 + 70 * K ^ 2 - 70 * K * x +
              35 * x ^ 2 - 50 * x + 48) / 360 * b 6 1 +
          (x - K - 1) * (K - 1) * (2 * K ^ 2 - 2 * K * x + x ^ 2 - 5 * x + 12) / 360 * b 6 2 +
          (x - K - 1) * (x - K - 2) * (K - 1) * (K - 2) / 360 * b 6 3) := by
  intro b c K
  have bz (j : ℕ) : b j 0 = 1 := by simp [b]
  have bs (j : ℕ) : b j j = 1 := by simp [b]
  have hs (j i : ℕ) (hi : i ≤ j) : b j (j - i) = b j i := by
    simpa only [b, Nat.sub_mul] using congrArg (fun z : ℕ => (z : ℚ))
      (Nat.choose_symm (Nat.mul_le_mul_right p hi))
  have h32 : b 3 2 = b 3 1 := hs 3 1 (by decide)
  have h43 : b 4 3 = b 4 1 := hs 4 1 (by decide)
  have h54 : b 5 4 = b 5 1 := hs 5 1 (by decide)
  have h53 : b 5 3 = b 5 2 := hs 5 2 (by decide)
  have h65 : b 6 5 = b 6 1 := hs 6 1 (by decide)
  have h64 : b 6 4 = b 6 2 := hs 6 2 (by decide)
  let r (j : ℕ) := Ring.choose x k * ∑ s ∈ range (j + 1),
    b j s / (j.choose s : ℚ) * Ring.choose (k : ℚ) s * Ring.choose (x - k) (j - s)
  calc
    _ = ∑ l ∈ Icc 1 6, ∑ j ∈ range (l + 1),
        (-1 : ℚ) ^ (l - j) * Ring.choose (x - j) (l - j) * r j := by
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have h := weighted_row b x l j k (Nat.le_of_lt_succ (mem_range.mp hj))
      simpa only [c, r, mul_ite, mul_zero, mul_assoc, mul_left_comm, mul_comm] using
        congrArg (fun z => (-1 : ℚ) ^ (l - j) * z) h
    _ = -r 0 + ∑ j ∈ range 7, Ring.choose (6 - x) (6 - j) * r j := sixth_weights x r
    _ = _ := by
      dsimp only [r]
      generalize Ring.choose x k = t
      norm_num [sum_range_succ, bz, bs, h32, h43, h54, h53, h65, h64, Nat.choose,
        Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right,
        descPochhammer_zero, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, Polynomial.smeval_one, Nat.factorial]
      simp only [← Polynomial.C_ofNat, Polynomial.smeval_C]
      norm_num [zsmul_eq_mul]
      dsimp only [K]
      generalize (k : ℚ) = u
      ring

/-- **The congruence for $\binom{np}{kp}$ modulo $p^7$.** Let $p \ge 11$ be a prime, let $k$ be a
natural number and let $n$ be an integer. For an integer $x$ and a natural number $r$ write
$\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and let $v_p$ be the $p$-adic valuation on
$\mathbb{Q}$. Put
$$
C_{00} = -\frac{1}{360} \big(2k^4 - 4k^3 n + 11k^2 n^2 - 9k n^3 + 6n^4 - 105k^2 n + 105k n^2 -
105n^3 + 350k^2 - 350kn + 700n^2 - 2205n + 3248\big),
$$
$C_{21} = (6-n)(5-n)(4-n)(3-n)/24$, $C_{31} = (n-2)(6-n)(5-n)(4-n)/18$,
$C_{41} = (6-n)(5-n)(2k^2 - 2kn + n^2 - 3n + 4)/24$,
$C_{42} = (n-k-1)(k-1)(6-n)(5-n)/24$,
$C_{51} = (4-n)(n-6)(3k^2 - 3kn + n^2 - 2n + 3)/60$,
$C_{52} = (k+1-n)(k-1)(n-4)(n-6)/60$,
$$
C_{61} = \frac{1}{360} \big(2k^4 - 4k^3 n + 6k^2 n^2 - 4k n^3 + n^4 - 30k^2 n + 30k n^2 -
10n^3 + 70k^2 - 70kn + 35n^2 - 50n + 48\big),
$$
$C_{62} = (n-k-1)(k-1)(2k^2 - 2kn + n^2 - 5n + 12)/360$ and
$C_{63} = (n-k-1)(n-k-2)(k-1)(k-2)/360$, and let
$$
X = \binom{np}{kp} - \binom{n}{k} - \frac{k(n-k)}{2} \binom{n}{k} \Big(C_{00} +
\sum_{j=2}^{6} \sum_{i=1}^{\lfloor j/2 \rfloor} C_{ji} \binom{jp}{ip}\Big).
$$
Then either $X = 0$, or $\binom{n}{7} \ne 0$ and $v_p(X) \ge 7 + v_p\big(\binom{n}{7}\big)$; that
is, $X \equiv 0 \pmod{p^{7+v_p(\binom{n}{7})}}$, and $X = 0$ when $\binom{n}{7} = 0$.

Two coefficients differ from the printed paper and follow its Definition 1 and Theorem 4:
$C_{00}$ has the prefactor $-1/360$ (printed $-1/720$), and $C_{63}$ has the factor
$(n-k-1)(n-k-2)$ (printed $(k-n-1)(k-n-2)$). With the printed values the congruence fails
already modulo $p$, for instance at $p = 11$, $n = 7$, $k = 1$. The paper allows
$n \in \mathbb{Z}_p$; only integers $n$ are covered here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Proposition 6
(`integers-2026-A32-prop-6`). -/
public theorem ringChoose_mul_prime_sub_congr_pow_seven (p k : ℕ) (n : ℤ) (hp : p.Prime)
    (hp11 : 11 ≤ p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let b : ℕ → ℕ → ℚ := fun j i => ((j * p).choose (i * p) : ℚ)
    let N : ℚ := n
    let K : ℚ := k
    let X : ℚ := C (n * p) (k * p) - C n k -
      K * (N - K) / 2 * C n k *
        (-(2 * K ^ 4 - 4 * K ^ 3 * N + 11 * K ^ 2 * N ^ 2 - 9 * K * N ^ 3 + 6 * N ^ 4 -
              105 * K ^ 2 * N + 105 * K * N ^ 2 - 105 * N ^ 3 + 350 * K ^ 2 - 350 * N * K +
              700 * N ^ 2 - 2205 * N + 3248) / 360 +
          (6 - N) * (5 - N) * (4 - N) * (3 - N) / 24 * b 2 1 +
          (N - 2) * (6 - N) * (5 - N) * (4 - N) / 18 * b 3 1 +
          (6 - N) * (5 - N) * (2 * K ^ 2 - 2 * K * N + N ^ 2 - 3 * N + 4) / 24 * b 4 1 +
          (N - K - 1) * (K - 1) * (6 - N) * (5 - N) / 24 * b 4 2 +
          (4 - N) * (N - 6) * (3 * K ^ 2 - 3 * K * N + N ^ 2 - 2 * N + 3) / 60 * b 5 1 +
          (-N + K + 1) * (K - 1) * (N - 4) * (N - 6) / 60 * b 5 2 +
          (2 * K ^ 4 - 4 * K ^ 3 * N + 6 * K ^ 2 * N ^ 2 - 4 * K * N ^ 3 + N ^ 4 -
              30 * K ^ 2 * N + 30 * K * N ^ 2 - 10 * N ^ 3 + 70 * K ^ 2 - 70 * K * N +
              35 * N ^ 2 - 50 * N + 48) / 360 * b 6 1 +
          (N - K - 1) * (K - 1) * (2 * K ^ 2 - 2 * K * N + N ^ 2 - 5 * N + 12) / 360 * b 6 2 +
          (N - K - 1) * (N - K - 2) * (K - 1) * (K - 2) / 360 * b 6 3)
    X = 0 ∨ (C n 7 ≠ 0 ∧ 7 + padicValRat p (C n 7) ≤ padicValRat p X)
    := by
  have hmap (z : ℤ) (r : ℕ) : ((Ring.choose z r : ℤ) : ℚ) = Ring.choose (z : ℚ) r :=
    Ring.map_choose (Int.castRingHom ℚ) z r
  have h := ringChoose_mul_prime_sub_congr_sum_d p 6 k n hp (by omega)
  have hsum := sum_d_six p k (n : ℚ)
  dsimp only at h hsum
  simp only [hmap, Int.cast_sub, Int.cast_natCast, Ring.choose_natCast] at h
  rw [hsum] at h
  simpa only [hmap, Nat.reduceAdd, Nat.cast_ofNat, one_mul] using h

end MetaMathlibExt
