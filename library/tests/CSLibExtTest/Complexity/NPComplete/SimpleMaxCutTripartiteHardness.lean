/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutTripartiteHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTripartiteHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite

/-- Under one polynomial-time map, the target accepts the image of the empty conjunction
and rejects the images of a formula with an empty clause and a malformed bit string. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simpleMaxCutTripartiteDec (f (encodeCNF [])) = true ∧
    simpleMaxCutTripartiteDec (f (encodeCNF [[]])) = false ∧
    simpleMaxCutTripartiteDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_simpleMaxCutTripartite
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutTripartiteHardness
