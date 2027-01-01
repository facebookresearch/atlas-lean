/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for the reduction to claw-free SIMPLE MAX CUT -/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutClawFreeHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree

/-- The same reduction distinguishes an empty conjunction, a single empty clause, and an
undecodable input. Only the empty conjunction has a satisfying assignment. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simpleMaxCutClawFreeDec (f (encodeCNF [])) = true ∧
    simpleMaxCutClawFreeDec (f (encodeCNF [[]])) = false ∧
    simpleMaxCutClawFreeDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simpleMaxCutClawFree
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  rintro ⟨_, hv⟩
  simpa using hv [] (by simp)

open MetaMathlibExt.BitstringEncoding

/-- With two columns joined by one input edge the best cut has size `15`, not `16`. -/
example : simpleMaxCutClawFreeDec (bitEncode (target 2 [(0, 1)] 1)) = true ∧
    simpleMaxCutClawFreeDec (bitEncode (target 2 [(0, 1)] 0)) = false := by
  constructor
  · apply (correct (n := 2) (j := 1) (es := [(0, 1)]) (by decide) (by decide) (by decide)).mpr
    exact ⟨fun x => x == 0, by decide, by decide⟩
  · rw [Bool.eq_false_iff, Ne, correct (n := 2) (j := 0) (es := [(0, 1)])
      (by decide) (by decide) (by decide)]
    rintro ⟨g, hg, hc⟩
    cases h₀ : g 0 <;> cases h₁ : g 1 <;>
      simp [marked, show List.range 2 = [0, 1] by rfl, crosses, h₀, h₁] at hg hc

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutClawFreeHardness
