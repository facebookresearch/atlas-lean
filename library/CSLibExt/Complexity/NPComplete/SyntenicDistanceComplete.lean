/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SyntenicDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SyntenicDistanceHardness
import CSLibExt.Complexity.NPComplete.SyntenicDistanceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # SYNTENIC DISTANCE is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.SyntenicDistance

/-- **SYNTENIC DISTANCE is NP-complete.** The decision problem over bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: B. DasGupta, T. Jiang, S. Kannan, M. Li and E. Sweedyk, "On the complexity and
approximation of syntenic distance", Discrete Applied Mathematics 88 (1998), 59-82,
doi:10.1016/S0166-218X(98)00066-3; Definition 2.1 and Theorem 3.1 are numbered as in the
conference version (RECOMB 1997). -/
public theorem syntenicDistance_npComplete :
    Cslib.Complexity.NPComplete syntenicDistanceDec :=
  Cslib.Complexity.NPComplete.mk syntenicDistance_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_syntenicDistance)

end MetaMathlibExt.Complexity.NPComplete.SyntenicDistance
