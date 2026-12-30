/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.OrderableWordProblem.OrderedFree

namespace MathlibExt.GroupTheory.OrderableWordProblem

example (I : Type) [LinearOrder I] (e : Equiv.Perm I) (he : StrictMono e) :
    ∃ o : LinearOrder (FreeGroup I), ∀ a b c, o.lt a b →
      o.lt (c * FreeGroup.map e a * c⁻¹) (c * FreeGroup.map e b * c⁻¹) := by
  obtain ⟨o, ho, mono⟩ := ordered_free I
  let _ := o
  obtain ⟨hl, hr⟩ := (isBiInvariantOrder_iff_mulLeftMono_mulRightMono o).mp ho
  exact ⟨o, fun a b c h => (mul_lt_mul_iff_right _).mpr
    ((mul_lt_mul_iff_left _).mpr (mono e he a b h))⟩

end MathlibExt.GroupTheory.OrderableWordProblem
