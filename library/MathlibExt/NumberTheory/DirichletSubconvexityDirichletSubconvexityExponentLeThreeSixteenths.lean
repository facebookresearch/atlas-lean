/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.DirichletSubconvexity
import MathlibExt.NumberTheory.LSeries.Burgess.BurgessCentral

/-!
# The Dirichlet subconvexity exponent is at most 3/16

## Main results

* `MathlibExt.NumberTheory.DirichletSubconvexity.dirichletSubconvexityExponent_le_threeSixteenths`:
  the conductor-aspect Dirichlet subconvexity exponent, an extended real number, is at most
  $3/16$.

The proof combines Burgess's bound
`MathlibExt.NumberTheory.DirichletSubconvexity.burgessThreeSixteenths_admissible`, which says
that $3/16$ is an admissible conductor-aspect exponent, with
`MathlibExt.NumberTheory.DirichletSubconvexity.dirichletSubconvexityExponent_le_of_admissible`,
which bounds the exponent by every admissible one.

## References

* teorth/optimizationproblems `constants/62b.md`, commit
  `2c1968cd520b60f1cf3cf50749f7285e800e4e15`, citing Burgess (1963) through
  Petrow--Young (2020).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DirichletSubconvexity

/-- **The Dirichlet subconvexity exponent is at most 3/16.** The conductor-aspect Dirichlet
subconvexity exponent, an extended real number, is at most $3/16$.

Source: teorth/optimizationproblems `constants/62b.md`, commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, citing Burgess (1963) through
Petrow--Young (2020). -/
public theorem dirichletSubconvexityExponent_le_threeSixteenths :
    dirichletSubconvexityExponent ≤ (((3 : ℝ) / 16 : ℝ) : EReal) :=
  dirichletSubconvexityExponent_le_of_admissible burgessThreeSixteenths_admissible

end MathlibExt.NumberTheory.DirichletSubconvexity
