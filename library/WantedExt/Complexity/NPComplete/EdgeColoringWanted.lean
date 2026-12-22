/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Computability.CookLevin

/-!
# NP-hardness of EDGE COLORING

The membership proof and definitions are in `CSLibExt.Complexity.NPComplete.EdgeColoring`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeColoring

/-- **SAT reduces to EDGE COLORING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EDGE COLORING; I. Holyer, "The NP-completeness of edge-coloring" (1981).
-/
public theorem_wanted satDec_polyManyOneRed_edgeColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeColoringDec

end MetaMathlibExt.Complexity.NPComplete.EdgeColoring
