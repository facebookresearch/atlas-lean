/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.Tuple.Basic
public import MathlibExt.Logic.SumOfSquaresCertificate

@[expose] public section

open scoped BigOperators

namespace WantedExt.Logic.RepeatedSquaringCertificateBitLengthWanted

open MathlibExt.Logic.SumOfSquaresCertificateWanted (sum_of_squares_certificate)

/-- **Degree-two certificates for repeated squaring need exponentially many bits.**
In the $2n$ real variables $x_1,\ldots,x_n,y_1,\ldots,y_n$, impose the equations
$x_i^2=x_i$ and $2x_i y_i=y_i$ for $1\le i\le n$, the equations $y_i^2=y_{i+1}$
for $1\le i<n$, and the terminal equation $y_n^2=0$. Impose both box inequalities
$1-x_i^2\ge 0$ and $1-y_i^2\ge 0$ for $1\le i\le n$. Let
$p_n=(\sum_{i=1}^n x_i)-2y_1$.

There is a real constant $c>0$ such that for every integer $n\ge 1$, any identity
expressing $p_n+1/100$ as a finite sum of squares of rational affine forms, plus
nonnegative rational multiples of the box polynomials and arbitrary rational
multiples of the equation polynomials, is a certificate of degree at most two for
$p_n\ge -1/100$ and takes at least $c\,2^n$ bits to write. Count the constant term
and all $2n$ linear coefficients of each form, and one multiplier per constraint,
including zero entries. For each reduced fraction $u/v$ with $v>0$, count one sign
bit and the binary digits of $|u|$ and $v$, with zero written as one digit.

Source: R. O’Donnell, *SOS is not obviously automatizable, even approximately*,
ITCS 2017, doi:10.4230/LIPIcs.ITCS.2017.59. -/
theorem_wanted exists_pos_mul_two_pow_le_certificate_bits :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 0 < n),
        let R := MvPolynomial (Fin (n + n)) ℝ
        let z : Fin (n + n) → R := MvPolynomial.X
        let x : Fin n → R := fun i => z (Fin.castAdd n i)
        let y : Fin n → R := fun i => z (Fin.natAdd n i)
        let nextY : Fin n → R := fun i =>
          if h : i.val + 1 < n then y ⟨i.val + 1, h⟩ else 0
        let P : Fin (n + (n + n)) → R :=
          Fin.append (fun i : Fin n => x i ^ 2 - x i)
            (Fin.append (fun i : Fin n => 2 * x i * y i - y i)
              (fun i : Fin n => y i ^ 2 - nextY i))
        let Q : Fin (n + n) → R := fun j => 1 - z j ^ 2
        let Cq : ℚ → R := fun q => MvPolynomial.C (q : ℝ)
        let target : R := (∑ i, x i) - 2 * y ⟨0, hn⟩ + Cq (1 / 100)
        ∀ (k : ℕ) (offset : Fin k → ℚ) (slope : Fin k → Fin (n + n) → ℚ)
          (boxMul : Fin (n + n) → ℚ) (eqMul : Fin (n + (n + n)) → ℚ),
          let L : Fin k → R := fun t =>
            Cq (offset t) + ∑ j, Cq (slope t j) * z j
          let digits : ℕ → ℕ := fun u => Nat.log2 u + 1
          let bits : ℚ → ℕ := fun q => 1 + digits q.num.natAbs + digits q.den
          let totalBits : ℕ :=
            (∑ t, (bits (offset t) + ∑ j, bits (slope t j))) +
              (∑ j, bits (boxMul j)) + (∑ i, bits (eqMul i))
          ∀ (_hbox : ∀ j, 0 ≤ boxMul j)
            (_hid : target = (∑ t, L t ^ 2) + (∑ j, Cq (boxMul j) * Q j) +
              (∑ i, Cq (eqMul i) * P i)),
            (sum_of_squares_certificate (n + n) (n + (n + n)) (n + n) P Q).1 2 target ∧
              c * (2 : ℝ) ^ n ≤ (totalBits : ℝ)

end WantedExt.Logic.RepeatedSquaringCertificateBitLengthWanted
