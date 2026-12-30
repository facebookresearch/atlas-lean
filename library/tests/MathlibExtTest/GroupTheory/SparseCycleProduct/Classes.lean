/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Classes

namespace MathlibExt.GroupTheory.SparseCycleProduct

example : (1 : Equiv.Perm (Fin 5)).partition.parts.card = 5 := by
  rw [parts_card, MetaMathlibExt.cycleQuotientCount_one, Fintype.card_fin]

example (a π : alternatingGroup (Fin 1024))
    (ha : MetaMathlibExt.cycleQuotientCount a.val = 2) :
    ∃ x y z : alternatingGroup (Fin 1024),
      IsConj a x ∧ IsConj a y ∧ IsConj a z ∧ x * y * z = π := by
  apply cover <;> simp [ha]

end MathlibExt.GroupTheory.SparseCycleProduct
