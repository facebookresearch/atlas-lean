/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpperDominationDefs
import CSLibExt.Complexity.NPComplete.UpperDomination
import CSLibExt.Complexity.NPComplete.UpperDominationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # UPPER DOMINATION is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.UpperDomination

/-- **UPPER DOMINATION is NP-complete.** The decision problem over bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: G. A. Cheston, G. Fricke, S. T. Hedetniemi and D. P. Jacobs, "On the computational
complexity of upper fractional domination", Discrete Applied Mathematics 27(3) (1990), 195-207,
doi:10.1016/0166-218X(90)90065-K. -/
public theorem upperDomination_npComplete :
    Cslib.Complexity.NPComplete upperDominationDec :=
  Cslib.Complexity.NPComplete.mk upperDomination_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_upperDomination)

end MetaMathlibExt.Complexity.NPComplete.UpperDomination
