/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TEMPORAL CONSTRAINT SATISFACTION is NP-complete

Source:
R. Dechter, I. Meiri, and J. Pearl, "Temporal constraint networks", Artificial
Intelligence 49 (1991), 61-95, doi:10.1016/0004-3702(91)90006-6, Section 2
(TCSP) and Theorem 4.1 (deciding consistency of a TCSP is NP-hard; credited there
to E. Davis, private communication, 1989).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.TemporalConstraintSatisfactionMemNP
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction

/-!
# TEMPORAL CONSTRAINT SATISFACTION is NP-complete

INSTANCE: time-point variables `X₁, ..., Xₙ` with continuous domains, and constraints, each a
finite set of closed intervals `{[a₁, b₁], ..., [aₖ, bₖ]}` with rational endpoints: a unary
constraint on `Xᵢ` represents `(a₁ ≤ Xᵢ ≤ b₁) ∨ ... ∨ (aₖ ≤ Xᵢ ≤ bₖ)`, and a binary constraint on
`(Xᵢ, Xⱼ)` represents `(a₁ ≤ Xⱼ - Xᵢ ≤ b₁) ∨ ... ∨ (aₖ ≤ Xⱼ - Xᵢ ≤ bₖ)`. QUESTION: is the network
consistent, i.e. is there an assignment of real values to the variables satisfying all
constraints?

Variables are `0, ..., n - 1`. A rational endpoint is a triple `(p, m, d)` standing for
`(p - m) / d` with `d > 0` (`Endpoint.val`). Dechter, Meiri and Pearl assume constraints are
given with pairwise disjoint intervals; overlapping intervals denote the same disjunction, so
that canonical form is not required here. Numbers use the canonical binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`CSLibExt.Complexity.NPComplete.TemporalConstraintSatisfactionMemNP` proves membership in
`Cslib.Complexity.NP`. This module states the polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to TEMPORAL CONSTRAINT SATISFACTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying hardness: Davis, as credited in Dechter, Meiri and Pearl (1991), §4, Theorem
4.1(i), p. 73 (a reduction from 3-colouring). -/
public theorem_wanted satDec_polyManyOneRed_temporalConstraintSatisfaction :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec temporalConstraintSatisfactionDec

end MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction
