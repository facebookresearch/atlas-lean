/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachineMemNP

/-! # Certificate checks for code generation on a one-register machine -/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine

example : codeGenerationOnAOneRegisterMachineDec ∈ Cslib.Complexity.NP :=
  codeGenerationOnAOneRegisterMachine_mem_NP

-- Isolated vertices start in memory, even with a large binary vertex count.
example : check (2 ^ 64, [], 1) (table 0, []) := by
  simp [check, clocks, table, distinct, bounded, degree, indices]

-- The intermediate result can stay in the register, but the root needs a STORE.
private def chain : Instance := (3, [(2, 1), (1, 0)], 4)

example : check chain (table 6, [(0, 0), (2, 1), (2, 2), (1, 2)]) := by
  simp only [check, clocks, distinct, bounded, degree, ok, known, leaf, root]
  decide

example : ¬ check chain (table 5, [(0, 0), (2, 1), (2, 2)]) := by
  rintro ⟨_, _, _, _, _, _, _, _, stored⟩
  have hs := stored (2, 1) (by simp [chain]) (by simp [root, chain])
  simp at hs

-- A nonleaf that has not been stored cannot be used as the second operand.
example : ¬ ok (4, [(3, 2), (3, 1), (1, 0)], 5) (table 3) [(0, 2), (2, 3)] 1 := by
  simp only [ok, known, leaf]
  decide

-- A duplicate arc is detected by position, not just by adjacency.
example : ¬ distinct [(0, 1), (0, 1)] (table 2) := by
  simp only [distinct]
  decide

-- A cycle with no root cannot pass merely by supplying an empty trace.
example : ¬ check (2, [(0, 1), (1, 0)], 1) (table 2, []) := by
  rintro ⟨_, _, _, _, _, _, _, visited, _⟩
  simpa using visited (0, 1) (by simp)

-- Supplying both lengths is not enough if the table skips position one.
example : ¬ clocks [(0, []), (2, [0, 0])] [(0, 1), (1, 2)] [] := by
  unfold clocks
  decide

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
