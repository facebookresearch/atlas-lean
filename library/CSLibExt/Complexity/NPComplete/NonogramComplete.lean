/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonogramDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.NonogramHardness
import CSLibExt.Complexity.NPComplete.NonogramMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # NONOGRAM is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.Nonogram

/-- **NONOGRAM is NP-complete.** The decision problem over bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Nobuhisa Ueda and Tadaaki Nagao, "NP-completeness results for nonogram via parsimonious
reductions" (1996). -/
public theorem nonogram_npComplete :
    Cslib.Complexity.NPComplete nonogramDec :=
  Cslib.Complexity.NPComplete.mk nonogram_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_nonogram)

end MetaMathlibExt.Complexity.NPComplete.Nonogram
