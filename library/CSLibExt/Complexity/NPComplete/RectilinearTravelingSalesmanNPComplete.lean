/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness
import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# RECTILINEAR TRAVELING SALESMAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

/-- **RECTILINEAR TRAVELING SALESMAN is NP-complete.** The decision problem RECTILINEAR TRAVELING
SALESMAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND23] GEOMETRIC TRAVELING SALESMAN, p. 212,
comment; M. R. Garey, R. L. Graham, and D. S. Johnson, "Some NP-complete geometric problems", Proc.
8th Annual ACM Symposium on Theory of Computing (1976), 10-22, doi:10.1145/800113.803626. -/
public theorem rectilinearTravelingSalesman_npComplete :
    Cslib.Complexity.NPComplete rectilinearTravelingSalesmanDec :=
  Cslib.Complexity.NPComplete.mk rectilinearTravelingSalesman_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_rectilinearTravelingSalesman)

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
