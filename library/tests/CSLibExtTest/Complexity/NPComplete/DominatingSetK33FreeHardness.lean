/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to DOMINATING SET for K₃,₃-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free

open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- An encoded formula is mapped to a yes-instance exactly when it is satisfiable, and the empty bit
-- string, which encodes no formula, is mapped to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, dominatingSetK33FreeDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    dominatingSetK33FreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dominatingSetK33Free
  exact ⟨f, hf, fun φ => by rw [← h, satDec_encodeCNF],
    (h []).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩

example : NPHard dominatingSetK33FreeDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_dominatingSetK33Free

end MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free
