/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceMemNP

public section

namespace MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

/-- **3SAT reduces to RESILIENCE OF THE TRIANGLE QUERY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Freire, Gatterbauer, Immerman and Meliou (2015),
Proposition 10. -/
public theorem_wanted sat3Dec_polyManyOneRed_triangleQueryResilience :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec triangleQueryResilienceDec

end MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
