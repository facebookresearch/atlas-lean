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

end MathlibExt.NumberTheory.SquarefreeBinomialDensityErdosProblem378Wanted
