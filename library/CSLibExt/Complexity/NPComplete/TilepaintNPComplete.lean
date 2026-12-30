/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TilepaintDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TilepaintHardness
import CSLibExt.Complexity.NPComplete.TilepaintMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TILEPAINT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

/-- **TILEPAINT is NP-complete.** The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: C. Iwamoto and T. Ide, "Five Cells and Tilepaint are NP-complete", IEICE Transactions on
Information and Systems E105-D(3) (2022), 508-516, doi:10.1587/transinf.2021FCP0001, Theorem 1. -/
public theorem tilepaint_npComplete : Cslib.Complexity.NPComplete tilepaintDec :=
  Cslib.Complexity.NPComplete.mk tilepaint_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tilepaint)

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
