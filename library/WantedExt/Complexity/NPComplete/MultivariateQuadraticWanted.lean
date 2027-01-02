/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultivariateQuadraticDefs

/-!
# MQ is NP-complete over every finite field

For every finite field `F`, deciding whether a system of quadratic equations `pₖ(x) = yₖ`
(`1 ≤ k ≤ m`) over `F` in `n` variables has a solution `x ∈ Fⁿ` is NP-complete. The instances,
their encoding and the decision problem `mqDec F` are those of
`CSLibExt/Complexity/NPComplete/MultivariateQuadraticDefs`: the question is the decision
predicate of main's MQ problem `MultivariateQuadratic.multivariateQuadratic` over `F` (with
`n, m > 0`), undecodable or malformed bitstrings are no-instances, and NP-completeness is
`Cslib.Complexity.NPComplete` (membership in NP and NP-hardness under polynomial-time many-one
reductions). The field is fixed, not part of the input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultivariateQuadraticOverFiniteField

universe u

/-- **MQ is NP-complete over every finite field.** For every finite field `F`, the problem
`mqDec F`, which asks, for quadratic polynomials `p₁, …, pₘ` over `F` in `n` variables and a
target `y ∈ Fᵐ` (with `n, m > 0`), whether some `x ∈ Fⁿ` has `pₖ(x) = yₖ` for every `k`, is in NP
and is NP-hard under polynomial-time many-one reductions (`Cslib.Complexity.NPComplete`).

Sources: M. R. Garey and D. S. Johnson, *Computers and Intractability*, W. H. Freeman, 1979,
Appendix A7.2, Problem AN9, for `𝔽₂` (not read; unverified); [J. Patarin and L. Goubin, "Trapdoor
one-way permutations and multivariate polynomials", *ICICS 1997*, LNCS 1334, Springer, 1997,
Section 2](https://doi.org/10.1007/BFb0028491), for general finite fields (not read; unverified). -/
public theorem_wanted mq_npComplete (F : Type u) [Field F] [Fintype F] :
    Cslib.Complexity.NPComplete (mqDec F)

end MetaMathlibExt.Complexity.NPComplete.MultivariateQuadraticOverFiniteField
