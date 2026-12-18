/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FLOW SHOP WITH TRANSPORTATION DELAYS F2|p_ij=1;t_i;r_i|ΣC_i is NP-complete

Source:
P. Brucker, T. C. E. Cheng, S. Knust and N. V. Shakhlevich, "Complexity results for flow-shop
and open-shop scheduling problems with transportation delays", Annals of Operations Research
129 (2004), 81-106, doi:10.1023/B:ANOR.0000030683.64615.c8;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification,
class `f_tra` (flow-shop problems with transportation delays), Universität Osnabrück (last
update 2006).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)

/-!
# FLOW SHOP WITH TRANSPORTATION DELAYS F2|p_ij=1;t_i;r_i|ΣC_i is NP-complete

INSTANCE: `n` jobs, each consisting of two unit-time operations, the first on machine `M₁` and
the second on machine `M₂`; for each job `j` a release date `r_j ∈ ℤ₀⁺` and a transportation
delay `t_j ∈ ℤ₀⁺`; a bound `K`. Each machine processes at most one operation at a time; job `j`
cannot start before `r_j`; the second operation of job `j` cannot start until `t_j` time units
after the completion of its first operation (the delay uses no machine, and any number of jobs
can be in transit at once). QUESTION: is there a schedule whose total completion time
`∑_j C_j` is at most `K`, where `C_j` is the completion time of job `j`'s second operation?

In the three-field notation this is `F2|p_ij=1; t_i; r_i|∑ C_i`. Brucker and Knust's
classification lists it as minimal strongly NP-hard, citing Brucker, Cheng, Knust and
Shakhlevich (2004), whose survey of flow-shop and open-shop problems with transportation delays
derives new complexity results.

A schedule is the one of `UnitFlowShopTransportationDelaysDefs` (`F2|p_ij=1; t_i|C_max`):
`IsUnitFlowShopSchedule` with the job delays, i.e. each machine runs a one-processor schedule of
its unit operations and job `j`'s second operation starts at least `t_j` after its first
completes; here job `j`'s first operation also starts no earlier than `r_j`. Start times are
natural numbers: with integer data, shifting every operation of a feasible schedule as early as
its machine order and release dates allow gives an integral schedule with no later completion
times, so this does not change the answer. The jobs are `Fin n`, one per listed pair
`(r_j, t_j)`. Binary encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted unitFlowShopTransportationDelaysReleaseTimes_mem_NP :
    unitFlowShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i;r_i|∑ C_i`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Cheng, Knust and Shakhlevich (2004); Brucker and
Knust, scheduling classification, class `f_tra`. -/
public theorem_wanted satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopTransportationDelaysReleaseTimesDec

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
