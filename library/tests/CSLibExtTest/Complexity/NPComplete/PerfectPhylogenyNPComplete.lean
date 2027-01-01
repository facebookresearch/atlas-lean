/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PerfectPhylogenyNPComplete

namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogeny

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

example : perfectPhylogenyDec ∈ NP := perfectPhylogeny_npComplete.1

example (L : DecisionProblem) (h : L ∈ NP) : Cslib.CookLevin.PolyManyOneRed L perfectPhylogenyDec :=
  perfectPhylogeny_npComplete.2 L h

-- With zero characters, two species can occupy the same vertex.
example : perfectPhylogenyDec (bitEncode ((0, [[], []]) : PerfectPhylogenyInstance)) = true := by
  simp only [perfectPhylogenyDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], 1, ⊥, fun _ => 0, fun _ _ => 0, SimpleGraph.IsTree.of_subsingleton,
    fun _ c => c.elim0, fun _ c => c.elim0, fun c => c.elim0⟩

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogeny
