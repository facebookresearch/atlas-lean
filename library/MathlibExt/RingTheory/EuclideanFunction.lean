/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Natural-number Euclidean functions

For a commutative integral domain `R`, the classical Euclidean property is
`∃ d : {a : R // a ≠ 0} → ℕ, IsEuclideanFunction d`.

## References

* [Keith Conrad, *Remarks about Euclidean Domains*
  (Definition 1.1, p. 1) (not read; unverified)][conradEuclideanDomains]
-/

namespace MathlibExt.RingTheory

/-- A **Euclidean function** on a commutative integral domain $R$ assigns a nonnegative integer
$d(a)$ to each nonzero $a$ in $R$. It satisfies $d(a) \le d(ab)$ for all nonzero $a,b$.
For every $x$ in $R$ and nonzero $b$ in $R$, there must be a quotient $q$ in $R$ such that
$r = x - bq$ is zero or $d(r) < d(b)$. No value at zero is needed.

Source: [Keith Conrad, *Remarks about Euclidean Domains*
(Definition 1.1, p. 1) (not read; unverified)][conradEuclideanDomains]. -/
@[expose] public def IsEuclideanFunction {R : Type*} [CommRing R] [IsDomain R]
    (d : {a : R // a ≠ 0} → ℕ) : Prop :=
  (∀ (a b : R) (ha : a ≠ 0) (hb : b ≠ 0), d ⟨a, ha⟩ ≤ d ⟨a * b, mul_ne_zero ha hb⟩) ∧
  ∀ (x b : R) (hb : b ≠ 0), ∃ q r : R, x = b * q + r ∧ ∀ hr : r ≠ 0, d ⟨r, hr⟩ < d ⟨b, hb⟩

end MathlibExt.RingTheory
