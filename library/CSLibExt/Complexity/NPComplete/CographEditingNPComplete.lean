/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CographEditingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CographEditingHardness
import CSLibExt.Complexity.NPComplete.CographEditingMemNP

/-!
# COGRAPH EDITING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CographEditing

/-- **COGRAPH EDITING is NP-complete.** The decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Y. Liu, J. Wang, J. Guo and J. Chen, "Complexity and parameterized algorithms for Cograph
Editing", Theoretical Computer Science 461 (2012), 45-54, doi:10.1016/j.tcs.2011.11.040. -/
public theorem cographEditing_npComplete :
    Cslib.Complexity.NPComplete cographEditingDec :=
  Cslib.Complexity.NPComplete.mk cographEditing_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cographEditing)

end MetaMathlibExt.Complexity.NPComplete.CographEditing
