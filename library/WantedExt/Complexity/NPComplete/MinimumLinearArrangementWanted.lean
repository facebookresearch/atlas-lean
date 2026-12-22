/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM LINEAR ARRANGEMENT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MINIMUM LINEAR
ARRANGEMENT.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumLinearArrangementDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement

/-!
# MINIMUM LINEAR ARRANGEMENT is NP-complete

An undirected graph and a bound `K`. The question is whether the vertices can be labeled with
`0, …, n - 1` (a bijection) so that the sum over edges of the label differences is at most `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The remaining target here is a polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`). Membership is proved in
`CSLibExt.Complexity.NPComplete.MinimumLinearArrangementMemNP`.
-/

/-- **SAT reduces to MINIMUM LINEAR ARRANGEMENT.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM LINEAR ARRANGEMENT. -/
public theorem_wanted satDec_polyManyOneRed_minimumLinearArrangement :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumLinearArrangementDec

end MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement
