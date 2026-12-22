/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BANDWIDTH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BANDWIDTH; C. H.
Papadimitriou, "The NP-completeness of the bandwidth minimization problem" (1976).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BandwidthDefs
public import CSLibExt.Complexity.NPComplete.BandwidthMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Bandwidth

/-!
# BANDWIDTH is NP-complete

An undirected graph and a bound `K`. The question is whether the vertices can be labeled with
`0, …, n - 1` (a bijection) so that the endpoints of every edge receive labels differing by at
most `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

`CSLibExt.Complexity.NPComplete.BandwidthMemNP` defines the decision problem and proves its
membership in `Cslib.Complexity.NP`. This module states the remaining polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to BANDWIDTH.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BANDWIDTH; C. H. Papadimitriou, "The NP-completeness of the bandwidth
minimization problem" (1976). -/
public theorem_wanted satDec_polyManyOneRed_bandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bandwidthDec

end MetaMathlibExt.Complexity.NPComplete.Bandwidth
