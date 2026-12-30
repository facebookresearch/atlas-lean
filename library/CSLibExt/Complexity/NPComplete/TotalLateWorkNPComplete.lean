/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalLateWorkDefs
import CSLibExt.Complexity.NPComplete.TotalLateWorkMemNP
import CSLibExt.Complexity.NPComplete.TotalLateWorkPartitionReduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Single-machine total late work is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

/-- The decision problem of bounding total late work on a single machine belongs to NP. Every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source:
C. N. Potts and L. N. Van Wassenhove, "Single machine scheduling to minimize total late work",
Operations Research 40 (1992), 586-595, doi:10.1287/opre.40.3.586.
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS1] (the definition of a one-processor
schedule). -/
public theorem totalLateWork_npComplete : Cslib.Complexity.NPComplete totalLateWorkDec :=
  Cslib.Complexity.NPComplete.mk totalLateWork_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalLateWork)

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
