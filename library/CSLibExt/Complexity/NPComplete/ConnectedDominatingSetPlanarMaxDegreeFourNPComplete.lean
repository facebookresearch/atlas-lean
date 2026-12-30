/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourHardness

/-!
# CONNECTED DOMINATING SET on planar graphs of maximum degree at most 4 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour

/-- **CONNECTED DOMINATING SET on planar graphs of maximum degree at most 4 is NP-complete.**
The input specifies a size bound `K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring
decision problem belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET, p. 190. D. S. Johnson,
"The NP-completeness column: an ongoing guide", Journal of Algorithms 5(1) (1984), 147-160,
doi:10.1016/0196-6774(84)90045-2, Section 3. -/
public theorem connectedDominatingSetPlanarMaxDegreeFour_npComplete :
    Cslib.Complexity.NPComplete connectedDominatingSetPlanarMaxDegreeFourDec :=
  Cslib.Complexity.NPComplete.mk connectedDominatingSetPlanarMaxDegreeFour_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_connectedDominatingSetPlanarMaxDegreeFour)

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour
