/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Greedy

namespace MathlibExt.GroupTheory.SparseCycleProduct

example (t : Equiv.Perm (Fin 7)) :
    ∃ u : Equiv.Perm (Fin 7), Equiv.Perm.sign u = 1 ∧
      MetaMathlibExt.cycleQuotientCount (u * 1 * u⁻¹ * t) ≤ 9 := by
  simpa only [MetaMathlibExt.cycleQuotientCount_one, Fintype.card_fin, max_eq_right (by decide : 2 ≤ 7),
    show 7 + 2 = 9 by decide] using
    minimize_even 1 t

example (c t : Equiv.Perm (Fin 6)) (h : MetaMathlibExt.cycleQuotientCount c = 1) :
    ∃ u : Equiv.Perm (Fin 6), MetaMathlibExt.cycleQuotientCount (u * c * u⁻¹ * t) ≤ 2 := by
  simpa only [h, max_eq_left (by decide : 1 ≤ 2)] using minimize c t

end MathlibExt.GroupTheory.SparseCycleProduct
