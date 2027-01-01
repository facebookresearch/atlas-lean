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
example : check (2 ^ 64, [], 1) [] := by
  simp [check, bounded, degree]

-- The intermediate result can stay in the register, but the root needs a STORE.
private def chain : Instance := (3, [(2, 1), (1, 0)], 4)

example : check chain [(0, 0), (2, 1), (2, 2), (1, 2)] := by
  simp [check, chain, bounded, degree, ok, known, leaf, root, row, prev, List.range_succ]

example : ¬ check chain [(0, 0), (2, 1), (2, 2)] := by
  rintro ⟨_, _, _, _, _, _, _, stored⟩
  have hs := stored (2, 1) (by simp [chain]) (by simp [root, chain])
  simp at hs

-- A nonleaf that has not been stored cannot be used as the second operand.
example : ¬ ok (4, [(3, 2), (3, 1), (1, 0)], 5) [(0, 2), (2, 3)] 1 := by
  simp only [ok, known, leaf]
  decide

-- A legal trace does not excuse a duplicate arc.
example : ¬ check (2, [(0, 1), (0, 1)], 3) [(0, 1), (2, 0), (1, 0)] := by
  simp [check]

-- A cycle with no root cannot pass merely by supplying an empty trace.
example : ¬ check (2, [(0, 1), (1, 0)], 1) [] := by
  rintro ⟨_, _, _, _, _, _, visited, _⟩
  simpa using visited (0, 1) (by simp)

-- The LOAD at position one cannot escape inspection or use a later STORE.
example : ¬ check (3, [(0, 1), (1, 2)], 5) [(0, 2), (0, 1), (1, 1), (2, 0), (1, 0)] := by
  simp [check, bounded, degree, ok, known, leaf, root, row, prev, List.range_succ]

-- The same nonleaf can be loaded after a STORE.
example : ok (3, [(0, 1), (1, 2)], 4) [(0, 2), (2, 1), (1, 1), (0, 1)] 3 := by
  simp only [ok, known, leaf]
  decide

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationOnAOneRegisterMachine
