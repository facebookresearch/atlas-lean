/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeSatDecPolyManyOneRedGeneDuplicationSpeciesTree
import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeGeneDuplicationSpeciesTreeMemNP

/-!
# GENE DUPLICATION (species tree inference) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

/-- **GENE DUPLICATION (species tree inference) is NP-complete.** The decision problem GENE
DUPLICATION (species tree inference) on bitstrings belongs to NP, and every decision problem in NP
has a polynomial-time many-one reduction to it.

Sources:
- B. Ma, M. Li, and L. Zhang, "From gene trees to species trees", SIAM Journal on Computing 30(3)
  (2000), 729-752, doi:10.1137/S0097539798343362.
- M. S. Bansal, O. Eulenstein, and A. Wehe, "The gene-duplication problem: near-linear time
  algorithms for NNI-based local searches", IEEE/ACM Transactions on Computational Biology and
  Bioinformatics 6(2) (2009), 221-231, doi:10.1109/TCBB.2009.7, Section 2 (the model and Problem 1)
  and Section 1. -/
public theorem geneDuplicationSpeciesTree_npComplete :
    Cslib.Complexity.NPComplete geneDuplicationSpeciesTreeDec :=
  Cslib.Complexity.NPComplete.mk geneDuplicationSpeciesTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_geneDuplicationSpeciesTree)

end MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
