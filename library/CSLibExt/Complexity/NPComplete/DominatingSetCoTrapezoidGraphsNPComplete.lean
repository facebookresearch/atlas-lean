/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphsMemNP

/-!
# DOMINATING SET on co-trapezoid graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

/-- **DOMINATING SET on co-trapezoid graphs is NP-complete.** The input specifies a size bound
`K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring decision problem belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: J. M. Keil and P. Belleville, "Dominating the complements of bounded tolerance graphs
and the complements of trapezoid graphs", Discrete Applied Mathematics 140(1-3) (2004), 73-89,
doi:10.1016/j.dam.2003.04.004. I. Dagan, M. C. Golumbic and R. Y. Pinter, "Trapezoid graphs and
their coloring", Discrete Applied Mathematics 21 (1988), 35-46, doi:10.1016/0166-218X(88)90032-7
(trapezoid graphs). M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET. -/
public theorem dominatingSetCoTrapezoidGraphs_npComplete :
    Cslib.Complexity.NPComplete dominatingSetCoTrapezoidGraphsDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetCoTrapezoidGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dominatingSetCoTrapezoidGraphs)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
