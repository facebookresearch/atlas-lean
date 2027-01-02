/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IndependentSetK14FreeHardness
import CSLibExt.Complexity.NPComplete.IndependentSetK14FreeMemNP

/-!
# INDEPENDENT SET on $K_{1,4}$-free graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free

/-- **INDEPENDENT SET on $K_{1,4}$-free graphs is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 195, problem [GT20] INDEPENDENT SET. M. R. Garey, D.
S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer
Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1. ISGCI, *Information System on
Graph Classes and their Inclusions*, class `gc_388` (K_1,4-free), problem Independent set:
NP-complete. -/
public theorem independentSetK14Free_npComplete :
    Cslib.Complexity.NPComplete independentSetK14FreeDec :=
  Cslib.Complexity.NPComplete.mk independentSetK14Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_independentSetK14Free)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free
