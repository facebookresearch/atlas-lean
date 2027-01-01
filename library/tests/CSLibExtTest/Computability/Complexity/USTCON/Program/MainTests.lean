/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Main
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Main

/-! Tests for the decider of undirected s-t connectivity as a term and as a register program.

The evaluator of terms keeps loop accumulators as functions, so its running time can
grow exponentially with the number of loop rounds; the tests check the size parameters and the
axioms of the main results, not the terms on encoded instances. -/

namespace Cslib.Complexity.USTCON.Program.Tests

open Cslib.Complexity.LogReg

-- The size parameters of the decider with `d = 2` on inputs of length `1`: `ℓ = 4 ⌈log₂ 32⌉`
-- levels and walks of length `⌈log₂ (2 · (2⁴)^20)⌉ + 1`.
#guard numLevels 2 2 1 = 20
#guard walkLength 2 2 1 = 82

end Cslib.Complexity.USTCON.Program.Tests

#print axioms Cslib.Complexity.USTCON.Program.exists_program_ustcon
#print axioms Cslib.Complexity.USTCON.Program.mem_LogSpace_ustcon
#print axioms Cslib.Complexity.USTCON.Program.eval_mainT
#print axioms Cslib.Complexity.USTCON.Program.bounded_mainT
#print axioms Cslib.Complexity.USTCON.Program.polyBound_totalBound
#print axioms Cslib.Complexity.LogReg.Tm.exists_program
#print axioms Cslib.Complexity.USTCON.Program.eval_rotT
#print axioms Cslib.Complexity.USTCON.Program.bounded_rotT
