/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ZeroOneILPHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! Boundary cases and hardness transfer for the SAT reduction. -/

namespace CSLibExtTest.ZeroOneILPHardness

open Cslib.Complexity Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

-- The same polynomial-time map must distinguish the empty conjunction from an
-- empty clause and reject the empty string, which lacks even a length prefix.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    zeroOneILPDec (f (encodeCNF [])) = true ∧
    zeroOneILPDec (f (encodeCNF [[]])) = false ∧ zeroOneILPDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_zeroOneILP
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
    simp at hm
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

example : NPHard zeroOneILPDec :=
  NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_zeroOneILP

end CSLibExtTest.ZeroOneILPHardness
