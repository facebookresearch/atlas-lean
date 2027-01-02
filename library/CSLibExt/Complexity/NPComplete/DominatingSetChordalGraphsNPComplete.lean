/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphsMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphs

/-!
# DOMINATING SET on chordal graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs

/-- **DOMINATING SET on chordal graphs is NP-complete.** The input specifies a size bound `K`
with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: K. S. Booth and J. H. Johnson, "Dominating sets in chordal graphs", SIAM Journal on
Computing 11(1) (1982), 191-199, doi:10.1137/0211015. M. R. Garey and D. S. Johnson, *Computers
and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem
[GT2] DOMINATING SET. -/
public theorem dominatingSetChordalGraphs_npComplete :
    Cslib.Complexity.NPComplete dominatingSetChordalGraphsDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetChordalGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dominatingSetChordalGraphs)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs
