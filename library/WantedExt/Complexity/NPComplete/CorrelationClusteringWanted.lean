/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.CorrelationClustering
public import CSLibExt.Computability.CookLevin

/-!
# NP-hardness of CORRELATION CLUSTERING

Source:
N. Bansal, A. Blum and S. Chawla, "Correlation clustering", Machine Learning 56 (2004),
89-113, doi:10.1023/B:MACH.0000033116.57574.95, Section 3 (decision version of minimizing
disagreements; reduction from PARTITION INTO TRIANGLES).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CorrelationClustering

/-- **SAT reduces to CORRELATION CLUSTERING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Bansal, Blum and Chawla (2004), Section 3. -/
public theorem_wanted satDec_polyManyOneRed_correlationClustering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec correlationClusteringDec

end MetaMathlibExt.Complexity.NPComplete.CorrelationClustering
