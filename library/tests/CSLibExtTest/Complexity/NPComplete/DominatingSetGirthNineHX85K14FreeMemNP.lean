/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP

/-! # Sparse domination certificates and graph restrictions -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free

example : dominatingSetGirthNineHX85K14FreeDec ∈ Cslib.Complexity.NP :=
  dominatingSetGirthNineHX85K14Free_mem_NP

-- The edge is stored in the opposite direction. Every isolated vertex is implicitly chosen.
example : Covers (1000000, [(0, 1)], 999999) [(1, 0)] := by
  simp [Covers, DominatingSet.WellFormed, Link]

example : ¬ Covers (1000000, [(0, 1)], 999998) [(1, 0)] := by
  simp [Covers]

-- Two distinct dominators of a single omitted vertex cannot earn two units of budget.
example : ¬ Covers (3, [(0, 1), (0, 2)], 1) [(0, 1), (0, 2)] := by
  simp [Covers]

-- A vertex used as a dominator must not itself be omitted.
example : ¬ Covers (3, [(0, 1), (1, 2)], 1) [(0, 1), (1, 2)] := by
  simp [Covers]

-- A valid certificate does not override a forbidden induced copy.
example : Covers (6, [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5)], 6) [] ∧
    ¬ WellFormed (6, [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5)], 6) := by
  refine ⟨by simp [Covers, DominatingSet.WellFormed], fun h => h.2.2.2.2.1 ?_⟩
  exact ⟨RelEmbedding.refl graphH.Adj⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free
