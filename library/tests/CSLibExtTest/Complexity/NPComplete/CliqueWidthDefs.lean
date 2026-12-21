/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueWidthDefs

/-!
# Boundary cases for CLIQUE-WIDTH
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueWidthDefs

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.CliqueWidth

example : cliqueWidthDec [] = false := rfl

example : cliqueWidthDec (bitEncode ((0, [], 1) : CliqueWidthInstance)) = false := by
  simp [cliqueWidthDec, WellFormed]

example : cliqueWidthDec (bitEncode ((2, [(0, 1), (1, 0)], 2) : CliqueWidthInstance)) = false := by
  simp [cliqueWidthDec, WellFormed]

example : cliqueWidthDec (bitEncode ((1, [], 0) : CliqueWidthInstance)) = false := by
  simp only [cliqueWidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, V, H, l, _, ⟨e⟩⟩
  exact Fin.elim0 (l (e 0))

example : cliqueWidthDec (bitEncode ((1, [], 1) : CliqueWidthInstance)) = true := by
  simp only [cliqueWidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], _, _, _, .vertex 0, ⟨⟨Equiv.ofUnique (Fin 1) Unit, ?_⟩⟩⟩
  intro x y
  simp [Subsingleton.elim x y]

end CSLibExtTest.Complexity.NPComplete.CliqueWidthDefs
