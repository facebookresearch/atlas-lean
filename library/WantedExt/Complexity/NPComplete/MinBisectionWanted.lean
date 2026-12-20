/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM BISECTION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MINIMUM BISECTION.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinBisection

/-!
# MINIMUM BISECTION is NP-complete

An undirected graph with an even number of vertices and a bound `K`. The question is whether
the vertices can be split into two sets of exactly `n / 2` vertices each with at most `K` edges
crossing, stated by forbidding `K + 1` crossing edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in NP, `minBisection_mem_NP`, is proved in
`CSLibExt.Complexity.NPComplete.MinBisectionMemNP`.
-/

/-- **SAT reduces to MINIMUM BISECTION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM BISECTION. -/
public theorem_wanted satDec_polyManyOneRed_minBisection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minBisectionDec

end MetaMathlibExt.Complexity.NPComplete.MinBisection
