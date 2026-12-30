/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CalculationSolitaireDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CalculationSolitaireHardness
import CSLibExt.Complexity.NPComplete.CalculationSolitaireCalculationSolitaireMemNP

/-!
# GENERALIZED CALCULATION SOLITAIRE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire

/-- **GENERALIZED CALCULATION SOLITAIRE is NP-complete.** The decision problem GENERALIZED
CALCULATION SOLITAIRE on bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: C. Iwamoto and T. Ide, "Calculation Solitaire is NP-complete", IEICE Transactions on
Information and Systems E106-D (2023), 328-332, doi:10.1587/transinf.2022FCL0002, Theorem 1. -/
public theorem calculationSolitaire_npComplete :
    Cslib.Complexity.NPComplete calculationSolitaireDec :=
  Cslib.Complexity.NPComplete.mk calculationSolitaire_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_calculationSolitaire)

end MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire
