/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPM FLOW SHOP WITH THREE JOBS (FMPM|n = 3|C_max) is NP-complete

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM flow-shop
model; Section 10.2: "Proceeding as for problem JMPM2|n = 3|C_max, FMPM|n = 3|C_max and
OMPM|n = 3|C_max can be shown to be NP-hard");
P. Brucker, B. Jurisch and A. Krämer, "Complexity of scheduling problems with multi-purpose
machines", Annals of Operations Research 70 (1997), 57-73, doi:10.1023/A:1018950911030;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose
machines", which lists `FMPM|n = 3|C_max` as NP-hard with the attribution to Brucker, Jurisch
and Krämer (1997).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed IsMPMFlowShopSchedule
  completionTime)

/-!
# MPM FLOW SHOP WITH THREE JOBS (FMPM|n = 3|C_max) is NP-complete

INSTANCE: machines `M_1, …, M_m`; an MPM flow shop with `r ≥ 1` stages and machine sets
`μ_1, …, μ_r ⊆ {M_1, …, M_m}`, pairwise different; exactly three jobs `J_1, J_2, J_3`, each
consisting of `r` operations `O_i1, …, O_ir` with processing times `p_ij ∈ ℤ₀⁺`; and a bound
`K`. QUESTION: is there a feasible schedule with makespan `max_i C_i ≤ K`?

The MPM flow-shop model and its schedules are those of `FMPM|prec; p_ij = 1|C_max`
(`CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs`, which states
Brucker's model with arbitrary processing times: `StagesWellFormed`, `IsMPMFlowShopSchedule`,
`completionTime`, reused here): operation `O_ij` runs on one machine of `μ_j`, `O_ij` cannot
start before `O_i,j-1` is completed, and no two time intervals `[S_ij, S_ij + p_ij)` overlap on
the same machine. There are no precedence constraints between jobs and no release dates. The
number of machines `m` and the number of stages `r` are part of the instance. Processing times
are listed per job, one list of `r` numbers each. Binary encoding of all numbers (the problem is
NP-hard in the ordinary sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **`FMPM|n = 3|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted multipurposeFlowShopThreeJobs_mem_NP :
    multipurposeFlowShopThreeJobsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to `FMPM|n = 3|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10; Brucker, Jurisch and Krämer
(1997); Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem_wanted satDec_polyManyOneRed_multipurposeFlowShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeFlowShopThreeJobsDec

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
