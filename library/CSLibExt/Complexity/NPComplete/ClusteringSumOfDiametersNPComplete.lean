/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersHardness

/-!
# CLUSTERING with the sum of cluster diameters is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

/-- **CLUSTERING with the sum of cluster diameters is NP-complete.** The bound applies to the
sum of the diameters of the prescribed number of nonempty clusters. The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [MS9] CLUSTERING (p. 281). P. Brucker, "On the
complexity of clustering problems", in *Optimization and Operations Research* (R. Henn, B.
Korte, and W. Oettli, eds.), Lecture Notes in Economics and Mathematical Systems 157, Springer
(1978), 45-54, doi:10.1007/978-3-642-95322-4_5. -/
public theorem clusteringSumOfDiameters_npComplete :
    Cslib.Complexity.NPComplete clusteringSumOfDiametersDec :=
  Cslib.Complexity.NPComplete.mk clusteringSumOfDiameters_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_clusteringSumOfDiameters)

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters
