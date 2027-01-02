/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveCellsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FiveCellsHardness
import CSLibExt.Complexity.NPComplete.FiveCellsMemNP

/-!
# FIVE CELLS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveCells

/-- **FIVE CELLS is NP-complete.** The decision problem FIVE CELLS on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: C. Iwamoto and T. Ide, "Five Cells and Tilepaint are NP-complete", IEICE Transactions on
Information and Systems E105-D(3) (2022), 508-516, doi:10.1587/transinf.2021FCP0001. -/
public theorem fiveCells_npComplete : Cslib.Complexity.NPComplete fiveCellsDec :=
  Cslib.Complexity.NPComplete.mk fiveCells_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_fiveCells)

end MetaMathlibExt.Complexity.NPComplete.FiveCells
