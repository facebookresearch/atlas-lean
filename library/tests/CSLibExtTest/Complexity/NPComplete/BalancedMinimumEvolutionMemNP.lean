/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BalancedMinimumEvolutionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open BitstringEncoding
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution (UTree)

example : balancedMinimumEvolutionDec ∈ Cslib.Complexity.NP := balancedMinimumEvolution_mem_NP

-- Opposite entries have different encodings of the same dissimilarity.
private abbrev sample : BalancedMinimumEvolutionInstance :=
  (2, [[(0, 1), (1, 3)], [(2, 6), (0, 1)]], (1, 3))

private noncomputable def edge : UTree (Fin 2) := ⟨.leaf 0, 0, .leaf 1⟩

example : verify (sample, witness edge 3 [1]) = true := by decide

-- Understating the pair contribution fails even though the claimed total meets the bound.
example : scoreOK sample 3 [0] (edge.pairs.map pairCode) = false := by decide

-- No leaf can justify itself by a binary join.
example (s b : Record) : forkOK s s b = false := by simp [forkOK]

example : balancedMinimumEvolutionDec [true] = false := rfl
example : bitDecode (α := Cert) [] = none := rfl

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
