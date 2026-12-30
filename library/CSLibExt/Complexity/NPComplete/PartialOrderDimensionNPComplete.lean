/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartialOrderDimensionMemNP
import CSLibExt.Complexity.NPComplete.PartialOrderDimensionSatDecPolyManyOneRedPartialOrderDimension
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTIAL ORDER DIMENSION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

/-- **PARTIAL ORDER DIMENSION is NP-complete.** The decision problem PARTIAL ORDER DIMENSION
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), open problem [OPEN7] PARTIAL ORDER DIMENSION; S. Felsner,
I. Mustaţă and M. Pergel, "The complexity of the partial order dimension problem: closing the gap",
SIAM Journal on Discrete Mathematics 31 (2017), 172-189, doi:10.1137/15M1007720, Section 1 (whether
a partial order has dimension at most $k$ is NP-complete for every fixed $k \ge 3$); M. Yannakakis,
"The complexity of the partial order dimension problem", SIAM Journal on Algebraic and Discrete
Methods 3(3) (1982), 351-358, doi:10.1137/0603036. -/
public theorem partialOrderDimension_npComplete :
    Cslib.Complexity.NPComplete partialOrderDimensionDec :=
  Cslib.Complexity.NPComplete.mk partialOrderDimension_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partialOrderDimension)

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension
