/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClosestStringMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ClosestStringSatDecPolyManyOneRedClosestString

/-!
# CLOSEST STRING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

/-- **CLOSEST STRING is NP-complete.** The decision problem CLOSEST STRING on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: J. Kevin Lanctot, Ming Li, Bin Ma, Shaojiu Wang and Louxin Zhang, "Distinguishing string
selection problems", Information and Computation 185 (2003), 41-55; Moti Frances and Ami Litman, "On
covering problems of codes" (1997). -/
public theorem closestString_npComplete : Cslib.Complexity.NPComplete closestStringDec :=
  Cslib.Complexity.NPComplete.mk closestString_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_closestString)

end MetaMathlibExt.Complexity.NPComplete.ClosestString
