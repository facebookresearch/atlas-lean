/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.WithBot
public import Mathlib.RingTheory.Valuation.Basic

/-!
# An existential ring formula for the maximal ideal in Dittmann's construction

In a complete field of characteristic zero with a valuation onto $\tfrac12\mathbb Z$ and
$v(p) = 1$, membership in the maximal ideal of the valuation ring is expressed by an existential
formula of the ring language.

## References

* [P. Dittmann, *Two examples concerning existential undecidability in
  fields*][dittmann2022twoexamples]
-/

public section

namespace WantedExt.Logic.DittmannMaximalIdealFormulaWanted

/-- **An existential ring formula for the maximal ideal in Dittmann's construction.** Let $p$ be
a prime and $M$ a field of characteristic zero with an additive valuation $v$ (`v`, with values in
`WithTop ℚ`, so that $v(0) = +\infty$ is `⊤`, $v(xy) = v(x) + v(y)$ and
$v(x + y) \ge \min(v(x), v(y))$) taking the nonzero elements of $M$ onto $\tfrac12\mathbb Z$,
with $v(p) = 1$. Assume that $M$ is complete for $d(x, y) = 2^{-v(x - y)}$: every sequence
$(s_m)$ with $v(s_m - s_{m'}) \to +\infty$ as $m, m' \to \infty$ has a limit $L \in M$ with
$v(s_m - L) \to +\infty$. Write $\mathfrak m_M = \{x \in M : v(x) > 0\}$ for the maximal ideal of
the valuation ring $\{x \in M : v(x) \ge 0\}$. Then for each integer $n > 2$ with $p \nmid n$ and
each $x \in M$,
$$x \in \mathfrak m_M \iff \exists y \in M\ (p y^n = p + x^n).$$
Here $p$ is the sum of $p$ copies of $1$ and the powers are repeated products, so for each such
$n$ the right-hand side is a parameter-free existential formula in the ring language
$\{+, -, \cdot, 0, 1\}$.

Source: [P. Dittmann, *Two examples concerning existential undecidability in fields* (§5, proof
of Theorem 5.1, p. 8)][dittmann2022twoexamples], where it is stated, in the equivalent form
$1 + x^n/p = y^n$, for the field of that proof and attributed to Hensel's lemma; published in
J. Symb. Log. 90(2) (2025), 552–563 (not read; unverified). -/
theorem_wanted existential_formula_for_maximal_ideal {M : Type*} [Field M] [CharZero M]
    (p : ℕ) (hp : p.Prime) (v : AddValuation M (WithTop ℚ))
    (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hv_onto : ∀ k : ℤ, ∃ x : M, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hvp : v (p : M) = 1)
    (hcomplete : ∀ s : ℕ → M,
      (∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - s m')) →
        ∃ L : M, ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - L))
    (n : ℕ) (hn : 2 < n) (hpn : ¬ p ∣ n) (x : M) :
    0 < v x ↔ ∃ y : M, (p : M) * y ^ n = (p : M) + x ^ n

end WantedExt.Logic.DittmannMaximalIdealFormulaWanted
