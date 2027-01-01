/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KClusteringSumDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KClusteringSumHardness
import CSLibExt.Complexity.NPComplete.KClusteringSumMemNP

/-!
# K-CLUSTERING SUM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

/-- K-CLUSTERING SUM is NP-complete for integer-valued metrics, counting ordered pairs within
each cluster. -/
public theorem kClusteringSum_npComplete :
    Cslib.Complexity.NPComplete kClusteringSumDec :=
  Cslib.Complexity.NPComplete.mk kClusteringSum_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kClusteringSum)

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
