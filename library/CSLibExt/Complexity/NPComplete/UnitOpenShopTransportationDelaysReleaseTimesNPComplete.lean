/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesHardness
import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Open shop `O2|p_ij=1;t_i;r_i|∑ C_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

/-- **TWO-MACHINE UNIT-TIME OPEN SHOP WITH DELAYS AND RELEASE DATES, TOTAL COMPLETION TIME is
NP-complete.** The decision problem TWO-MACHINE UNIT-TIME OPEN SHOP WITH DELAYS AND RELEASE DATES,
TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

In the three-field notation this is `O2|p_ij=1;t_i;r_i|∑ C_i`. An instance gives a release date and
a delay for each job and a bound `K`. Each job has one unit-time operation on each of two machines,
in either order; neither starts before the release date, and the one processed second starts no
earlier than the job's delay after the completion of the other. The question is whether some
feasible schedule has total completion time at most `K`. Numbers are written in binary, and
bitstrings that decode to no well-formed instance are no-instances.

Source: P. Brucker, T. C. E. Cheng, S. Knust and N. V. Shakhlevich, "Complexity results for
flow-shop and open-shop scheduling problems with transportation delays", Annals of Operations
Research 129 (2004), 81-106, doi:10.1023/B:ANOR.0000030683.64615.c8. P. Brucker and S. Knust,
*Complexity results for scheduling problems*, online classification, class `o_tra` (open-shop
problems with transportation delays), Universität Osnabrück (last update 2006). -/
public theorem unitOpenShopTransportationDelaysReleaseTimes_npComplete :
    Cslib.Complexity.NPComplete unitOpenShopTransportationDelaysReleaseTimesDec :=
  Cslib.Complexity.NPComplete.mk unitOpenShopTransportationDelaysReleaseTimes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitOpenShopTransportationDelaysReleaseTimes)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
