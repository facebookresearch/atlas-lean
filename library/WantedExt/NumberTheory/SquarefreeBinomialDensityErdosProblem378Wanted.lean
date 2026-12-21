/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Density of integers with many squarefree binomial coefficients (Erdős Problem 378)

Erdős Problem 378: let `r ≥ 0`. Does the density of the integers `n` for which `C(n, k)` is
squarefree for at least `r` values of `1 ≤ k < n` exist? Is it positive?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Squarefree
public import MathlibExt.Data.Set.Density

@[expose] public section

namespace MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #378, https://www.erdosproblems.com/378 (status
PROVED). UnsolvedMath record UM-30006845 (`EP-378`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Natural density is `Set.HasDensity` (MathlibExt). The two questions are separate targets, each for
every `r`. formal-conjectures has no statement of this problem.
-/

/-- The number of `1 ≤ k < n` for which `n.choose k` is squarefree. -/
def squarefreeBinomialCount (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k => Squarefree (n.choose k)).card

/-- Erdős Problem 378, first question: for every `r`, the set of `n` for which `n.choose k` is
squarefree for at least `r` values `1 ≤ k < n` has a natural density. -/
def squarefreeBinomialDensityExists : Prop :=
  ∀ r : ℕ, ∃ d : ℝ, {n : ℕ | r ≤ squarefreeBinomialCount n}.HasDensity d

/-- Erdős Problem 378, second question: for every `r` that density is positive. -/
def squarefreeBinomialDensityPos : Prop :=
  ∀ r : ℕ, ∃ d : ℝ, 0 < d ∧ {n : ℕ | r ≤ squarefreeBinomialCount n}.HasDensity d

/--
**Density of rows with many squarefree binomial coefficients exists.**
For every $r$, the set of natural numbers $n$ such that $\binom{n}{k}$ is squarefree for at least
$r$ values $1 \le k < n$ has a natural density.

It asserts the proposition [Erdős Problem 378, first
question](squarefree-binomial-density-exists.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #378, https://www.erdosproblems.com/378 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "Aggarwal and Cambie have observed
  this problem is resolved by the results of Granville and Ramaré [GrRa96] [...]").
- A. Granville and O. Ramaré, Explicit bounds on exponential sums and the scarcity of squarefree
  binomial coefficients, Mathematika (1996), 73–107.
-/
public theorem_wanted squarefreeBinomialDensityExists_holds : squarefreeBinomialDensityExists

/--
**Rows with many squarefree binomial coefficients have positive density.**
For every $r$, the set of natural numbers $n$ such that $\binom{n}{k}$ is squarefree for at least
$r$ values $1 \le k < n$ has a positive natural density.

It asserts the proposition [Erdős Problem 378, second
question](squarefree-binomial-density-pos.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #378, https://www.erdosproblems.com/378 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "Aggarwal and Cambie have observed
  this problem is resolved by the results of Granville and Ramaré [GrRa96] [...]").
- A. Granville and O. Ramaré, Explicit bounds on exponential sums and the scarcity of squarefree
  binomial coefficients, Mathematika (1996), 73–107.
-/
public theorem_wanted squarefreeBinomialDensityPos_holds : squarefreeBinomialDensityPos

end MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted
