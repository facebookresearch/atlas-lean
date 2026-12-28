/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Partial fractions indexed by the poles of a rational generating function

The factors `1 - z / α` are normalized at the origin. The polynomial part accommodates
numerators of arbitrary degree, including the case of a constant denominator.
-/

namespace WantedExt.Combinatorics

open Polynomial

/-- Let `N` and `D` be coprime complex polynomials with `D(0) ≠ 0`. Write `A` for the set of
roots of `D`, counted without repetition, and `m α` for the root multiplicity at `α`.
The quotient `F = N / D` is holomorphic off `A`. Each `α ∈ A` is nonzero, has `m α ≥ 1`,
and is a pole of `F` with meromorphic order `-m α`.

There are a polynomial `Q` and complex coefficients `c α j` such that, off `A`, `F(z)` equals
`Q(z)` plus the sum of `c α j * (1 - z / α) ^ (-j)` over `α ∈ A` and `1 ≤ j ≤ m α`.
For each `α ∈ A` the coefficient at `j = m α` is nonzero. The set `A` is empty exactly for
a nonzero constant denominator, in which case `F` agrees with `Q` everywhere. The value Lean
assigns to division by zero is immaterial: orders use punctured neighbourhoods.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§3.1, decomposition preceding Proposition 3.1, pp. 76–77)][pemantle2024acsv] for the normalized
factors and the numerator nonvanishing at each root; [P. Flajolet and R. Sedgewick,
*Analytic Combinatorics* (§IV.5.1, proof of Theorem IV.9, p. 256)][flajolet2009analytic] for the
partial fractions by pole order. The sources do not separately prove the empty-root case or
express pole orders using Lean's signed convention. -/
public theorem_wanted rational_pole_decomposition (N D : ℂ[X]) (hcop : IsCoprime N D)
    (hD : D.eval 0 ≠ 0) :
    let F := fun z : ℂ => N.eval z / D.eval z
    let A := D.roots.toFinset
    let m := fun α : ℂ => D.rootMultiplicity α
    (∀ z ∉ A, AnalyticAt ℂ F z) ∧
    (∀ α ∈ A, α ≠ 0 ∧ 1 ≤ m α ∧ MeromorphicAt F α ∧
      meromorphicOrderAt F α = (-(m α : ℤ) : ℤ)) ∧
    (A = ∅ ↔ ∃ d : ℂ, d ≠ 0 ∧ D = C d) ∧
    ∃ (Q : ℂ[X]) (c : ℂ → ℕ → ℂ),
      (∀ α ∈ A, c α (m α) ≠ 0) ∧
      (∀ z ∉ A, F z = Q.eval z +
        ∑ α ∈ A, ∑ j ∈ Finset.Icc 1 (m α), c α j * (1 - z / α) ^ (-(j : ℤ))) ∧
      (A = ∅ → ∀ z, F z = Q.eval z)

end WantedExt.Combinatorics
