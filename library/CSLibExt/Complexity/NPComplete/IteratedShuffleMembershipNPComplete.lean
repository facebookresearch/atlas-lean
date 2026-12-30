/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IteratedShuffleMembershipMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IteratedShuffleMembershipHardness

/-!
# ITERATED SHUFFLE MEMBERSHIP is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership

/-- **ITERATED SHUFFLE MEMBERSHIP is NP-complete.** The decision problem ITERATED SHUFFLE MEMBERSHIP
on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. K. Warmuth and D. Haussler, "On the complexity of iterated shuffle", Journal of Computer
and System Sciences 28 (1984), 345-358, doi:10.1016/0022-0000(84)90018-7 (as recorded by
M. Domaratzki, PhD thesis, Chapter 3, Theorem 3.2.1). -/
public theorem iteratedShuffleMembership_npComplete :
    Cslib.Complexity.NPComplete iteratedShuffleMembershipDec :=
  Cslib.Complexity.NPComplete.mk iteratedShuffleMembership_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_iteratedShuffleMembership)

end MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership
