/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnected
import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREEWIDTH ON LOCALLY CONNECTED GRAPHS is NP-complete

## References

- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
  SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024
  (NP-completeness of TREEWIDTH on all graphs, the source problem of the reduction).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "locally connected"
  (gc_932), problem treewidth decomposition: NP-complete, reference [1506].
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

/-- **TREEWIDTH ON LOCALLY CONNECTED GRAPHS is NP-complete.** The decision problem belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem treewidthLocallyConnected_npComplete :
    Cslib.Complexity.NPComplete treewidthLocallyConnectedDec :=
  Cslib.Complexity.NPComplete.mk treewidthLocallyConnected_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treewidthLocallyConnected)

end MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected
