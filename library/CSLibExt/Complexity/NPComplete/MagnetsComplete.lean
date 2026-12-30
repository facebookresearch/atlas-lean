/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MagnetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MagnetsHardness
import CSLibExt.Complexity.NPComplete.MagnetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MAGNETS is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.Magnets

/-- **MAGNETS is NP-complete.** The decision problem over bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Kölker (2012), Theorem 1 (membership: a solution is a certificate; hardness: a reduction
from monotone 1-in-3 satisfiability). -/
public theorem magnets_npComplete :
    Cslib.Complexity.NPComplete magnetsDec :=
  Cslib.Complexity.NPComplete.mk magnets_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_magnets)

end MetaMathlibExt.Complexity.NPComplete.Magnets
