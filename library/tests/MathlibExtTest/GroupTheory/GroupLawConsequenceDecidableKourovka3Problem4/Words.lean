/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Words

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

example (i : ℕ) (φ : FreeGroup ℕ →* FreeGroup ℕ) :
    eval φ (equation (power (letter i) 0) []) = 1 := by
  rw [eval_equation, eval_power, pow_zero, eval, ← FreeGroup.one_eq_mk, map_one]

example (s t : FreeGroup ℕ) :
    ∃ φ : FreeGroup ℕ →* FreeGroup ℕ, eval φ (letter 4) = s ∧ eval φ (letter 5) = t := by
  obtain ⟨φ, -, -, -, -, hs, ht⟩ := assign 1 1 1 1 s t
  exact ⟨φ, hs, ht⟩

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
