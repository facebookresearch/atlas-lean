/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoPrimeDCarmichael

/-! # Universal linear forms for absolute Lucas pseudoprimes -/

namespace MetaMathlibExt

@[expose] public section

/-- **Universal $D$-forms.** Let $D$ be an integer, $\sigma$ a list of integers, and
$f(x) = (a_1 x + b_1) \cdots (a_k x + b_k)$ a product of linear factors with integer coefficients.
Then $f$ is a universal $D$-form with respect to $\sigma$ when: every factor has $a_i \ne 0$ and
$\gcd(a_i, b_i) = 1$; for every prime $\ell$ there is an integer $x$ with $\ell \nmid f(x)$; and
for every integer $x$ at which every factor $a_i x + b_i$ is a positive prime, the product $f(x)$
is $D$-Carmichael and the Jacobi symbols $\left(\frac{D}{p}\right)$, for $p$ running through the
prime factors of $f(x)$ in increasing order and counted with multiplicity, form the list $\sigma$.

Here $x$ ranges over all integers rather than $x \ge 0$, since forms such as $p + D x$ are
used with $D < 0$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Section 1 (definition of a universal `D`-form). -/
def IsUniversalLinearDForm (D : ℤ) (σ : List ℤ) (l : List (ℤ × ℤ)) : Prop :=
  (∀ ab ∈ l, ab.1 ≠ 0 ∧ Int.gcd ab.1 ab.2 = 1) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * (x : ℤ) + ab.2).prod) ∧
    ∀ x : ℤ, (∀ ab ∈ l, 0 < ab.1 * x + ab.2 ∧ (ab.1 * x + ab.2).natAbs.Prime) →
      IsDCarmichael D (l.map fun ab => (ab.1 * x + ab.2).natAbs).prod ∧
        ((l.map fun ab => (ab.1 * x + ab.2).natAbs).prod.primeFactorsList.map
          fun p => jacobiSym D p) = σ

end

end MetaMathlibExt
