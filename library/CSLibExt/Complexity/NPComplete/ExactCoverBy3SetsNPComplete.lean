/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsExactCoverBy3SetsMemNP
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets

/-!
# EXACT COVER BY 3-SETS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- EXACT COVER BY 3-SETS is NP-complete.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EXACT
COVER BY 3-SETS. -/
public theorem exactCoverBy3Sets_npComplete :
    Cslib.Complexity.NPComplete exactCoverBy3SetsDec :=
  Cslib.Complexity.NPComplete.mk exactCoverBy3Sets_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_exactCoverBy3Sets)

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
