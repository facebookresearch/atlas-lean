/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM k-CUT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MAXIMUM k-CUT (the `k =
2` slice is MAX CUT).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxKCutDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxKCut

/-!
# MAXIMUM k-CUT is NP-complete

An undirected graph, a number `k` of parts, and a bound `K`. The question is whether the
vertices can be split into `k` parts with at least `K` edges crossing between parts, witnessed
by a sublist of at least `K` crossing edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the remaining polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.MaxKCutMemNP`.
-/

/-- **SAT reduces to MAXIMUM k-CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM k-CUT (the `k = 2` slice is MAX CUT). -/
public theorem_wanted satDec_polyManyOneRed_maxKCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxKCutDec

end MetaMathlibExt.Complexity.NPComplete.MaxKCut
