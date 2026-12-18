/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Maynard's sieve weights: definitions for the diagonalisation

The finite objects of Section 5 of J. Maynard, *Small gaps between primes*
(Ann. of Math. 181 (2015); arXiv:1311.4600), used to diagonalise the quadratic forms
`S₁` and `S₂`.

We work with `k`-tuples `r : Fin k → ℕ` of positive integers bounded by `M` (the box
`sieveBox k M`), a coefficient family `y : (Fin k → ℕ) → ℝ` and a modulus `W`.

* `sieveG n = ∏_{p ∣ n} (p - 2)`, which agrees with Maynard's completely multiplicative function
  `g` (`g(p) = p - 2`) on squarefree `n` only (`sieveG 25 = 3`, while `g(25) = 9`); it is only
  used at squarefree arguments;
* `IsSieveSupported M W y`: `y r ≠ 0` only for `r` in the box with `∏ rᵢ` squarefree, coprime
  to `W` and at most `M`;
* `sieveLambda M y d`: the sieve weight `λ_d` of Maynard's (5.8);
* `sieveYm M m y r`: Maynard's `y_r^{(m)}` of (5.23).

We also name the finite sums that appear in the error terms of the diagonalisation.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

/-- The box of `k`-tuples of integers in `[1, M]`.

Source: derived here. -/
def sieveBox (k M : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k => Icc 1 M

/-- `sieveG n = ∏_{p ∣ n} (p - 2)`, the product over the distinct prime factors of `n`. On
squarefree `n` this is Maynard's completely multiplicative function `g`, with `g(p) = p - 2`;
on other `n` the two differ, for instance `sieveG 25 = 3` while `g(25) = 9`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Lemma 5.2, which defines `g`; the squarefree-only variant `sieveG` is chosen
here. -/
noncomputable def sieveG (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)

/-- A coefficient family `y` is supported, relative to `M` and `W`, when `y r ≠ 0` only for
`r` in `sieveBox k M` with `∏ rᵢ` squarefree, coprime to `W` and at most `M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Section 5, the support of `y_r` stated after (5.8), with `∏ rᵢ ≤ M` in place of
`∏ rᵢ < R` and with each `rᵢ` in `[1, M]`. -/
def IsSieveSupported {k : ℕ} (M W : ℕ) (y : (Fin k → ℕ) → ℝ) : Prop :=
  ∀ r, y r ≠ 0 → r ∈ sieveBox k M ∧ Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W ∧
    ∏ i, r i ≤ M

/-- Maynard's sieve weight:
`λ_d = (∏ᵢ μ(dᵢ) dᵢ) ∑_{r ∈ sieveBox k M, dᵢ ∣ rᵢ ∀ i} y_r / ∏ᵢ φ(rᵢ)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.8), with the sum over `r` restricted to `sieveBox k M`. -/
noncomputable def sieveLambda {k : ℕ} (M : ℕ) (y : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)) *
    ∑ r ∈ sieveBox k M with ∀ i, d i ∣ r i, y r / ∏ i, ((r i).totient : ℝ)

/-- Maynard's `y_r^{(m)}`:
`y_r^{(m)} = (∏ᵢ μ(rᵢ) sieveG(rᵢ)) ∑_{d ∈ sieveBox k M, rᵢ ∣ dᵢ ∀ i, d_m = 1} λ_d / ∏ᵢ φ(dᵢ)`,
where `λ_d = sieveLambda M y d`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.23) and Lemma 5.2, with `sieveG` in place of `g` and the sum over `d`
restricted to `sieveBox k M`. -/
noncomputable def sieveYm {k : ℕ} (M : ℕ) (m : Fin k) (y : (Fin k → ℕ) → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  (∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * sieveG (r i)) *
    ∑ d ∈ sieveBox k M with (∀ i, r i ∣ d i) ∧ d m = 1,
      sieveLambda M y d / ∏ i, ((d i).totient : ℝ)

/-- `∑_{1 ≤ u ≤ M} μ(u)² / φ(u)`.

Source: derived here. -/
noncomputable def sumInvTotient (M : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 M, ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / (u.totient : ℝ)

/-- `∑_{1 ≤ u ≤ M, (u, W) = 1} μ(u)² / φ(u)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.12), where this sum appears over `u < R`. -/
noncomputable def sumInvTotientCoprime (M W : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 M with Nat.Coprime u W, ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 /
    (u.totient : ℝ)

/-- `∑_{1 ≤ u ≤ M, (u, W) = 1} μ(u)² / sieveG(u)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.25), where this sum appears over `u < R` with `g` in place of `sieveG`. -/
noncomputable def sumInvGCoprime (M W : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 M with Nat.Coprime u W, ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / sieveG u

/-- `∑_{1 ≤ s ≤ M} μ(s)² / φ(s)²`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.12), where this sum appears over all `s ≥ 1`. -/
noncomputable def sumInvTotientSq (M : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 M, ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2

/-- `∑ μ(s)² / φ(s)²` over `2 ≤ s ≤ M` all of whose prime factors exceed `D`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.12), where the corresponding sum runs over `s > D₀` coprime to `W`. -/
noncomputable def sumInvTotientSqTail (M D : ℕ) : ℝ :=
  ∑ s ∈ Icc 2 M with ∀ p ∈ s.primeFactors, D < p,
    ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / (s.totient : ℝ) ^ 2

/-- `∑_{1 ≤ s ≤ M} μ(s)² / sieveG(s)²`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.25), where this sum appears over all `s ≥ 1` with `g` in place of `sieveG`.
-/
noncomputable def sumInvGSq (M : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 M, ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / sieveG s ^ 2

/-- `∑ μ(s)² / sieveG(s)²` over `2 ≤ s ≤ M` all of whose prime factors exceed `D`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.25), where the corresponding sum runs over `s > D₀` coprime to `W`, with `g`
in place of `sieveG`. -/
noncomputable def sumInvGSqTail (M D : ℕ) : ℝ :=
  ∑ s ∈ Icc 2 M with ∀ p ∈ s.primeFactors, D < p,
    ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / sieveG s ^ 2

end MathlibExt.NumberTheory.MaynardSieve
