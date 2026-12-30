/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BChromaticNumberDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BChromaticNumberMemNP
import CSLibExt.Complexity.NPComplete.BChromaticNumberSatDecPolyManyOneRedBChromaticNumber

/-!
# B-CHROMATIC NUMBER is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

/-- **B-CHROMATIC NUMBER is NP-complete.** The input bound is a lower bound on the number of
colors in a b-coloring. The decision problem on bitstrings belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: R. W. Irving and D. F. Manlove, "The b-chromatic number of a graph", Discrete Applied
Mathematics 91 (1999), 127-141, doi:10.1016/S0166-218X(98)00146-2 (Theorem 3.3). -/
public theorem bChromaticNumber_npComplete :
    Cslib.Complexity.NPComplete bChromaticNumberDec :=
  Cslib.Complexity.NPComplete.mk bChromaticNumber_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_bChromaticNumber)

end MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
