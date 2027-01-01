/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Group

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

attribute [local instance] commutatorElement

example {l : Lamp} (x y : G l) : proj l (⁅x,y⁆ ^ 2) = 1 := seed_proj x y

example {l : Lamp} (x y v w s t : G l) (h : s.base.deg = 0) :
    mixed x y v w s t = 1 := by
  rw [mixed_eval, ← emit_zero]
  apply congrArg (emit l)
  funext k
  simp [h, delta, bin, CharTwo.add_self_eq_zero, Lamp.off]

example (l : Lamp) : ∃ x y : G l, ∀ v w s t : G l,
    (mixed x y v w s t).out 1 = delta l s.base.deg t.base.deg ⁅v.base,w.base⁆.pos := by
  obtain ⟨x, y, h⟩ := seed_parity l
  refine ⟨x, y, fun v w s t => ?_⟩
  rw [mixed_eval]
  simp [emit, h]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
