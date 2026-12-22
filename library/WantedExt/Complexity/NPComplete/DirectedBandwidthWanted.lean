/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED BANDWIDTH is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT41] DIRECTED
BANDWIDTH;
M. R. Garey, R. L. Graham, D. S. Johnson, and D. E. Knuth, "Complexity results
for bandwidth minimization", SIAM Journal on Applied Mathematics 34 (1978),
477-495, doi:10.1137/0134037.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.DirectedBandwidthDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth

/-- **SAT reduces to DIRECTED BANDWIDTH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT41]; Garey, Graham, Johnson,
and Knuth (1978). -/
public theorem_wanted satDec_polyManyOneRed_directedBandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedBandwidthDec

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth
