/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridHardness

/-!
# DOMINATING SET on partial grid graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

/-- **DOMINATING SET on partial grid graphs is NP-complete.** The input specifies a size bound
`K` with `1 ≤ K ≤ n` for a graph on `n` vertices. The bitstring decision problem belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET. B. N. Clark, C. J.
Colbourn and D. S. Johnson, "Unit disk graphs", Discrete Mathematics 86 (1990), 165-177,
doi:10.1016/0012-365X(90)90358-O (DOMINATING SET on grid graphs). M. de Berg, H. L. Bodlaender,
S. Kisfaludi-Bak, D. Marx and T. C. van der Zanden, "A framework for
exponential-time-hypothesis-tight algorithms and lower bounds in geometric intersection graphs",
SIAM Journal on Computing 49 (2020), 1291-1331, doi:10.1137/20M1320870, arXiv:1803.10633,
Theorem 32 (a reduction from 3-SAT to DOMINATING SET on induced grid graphs). ISGCI,
*Information System on Graph Classes and their Inclusions*, class `gc_440` (partial grid),
problem Domination: NP-complete (on grid graphs, Clark, Colbourn and Johnson 1990). -/
public theorem dominatingSetPartialGrid_npComplete :
    Cslib.Complexity.NPComplete dominatingSetPartialGridDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetPartialGrid_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_dominatingSetPartialGrid)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
