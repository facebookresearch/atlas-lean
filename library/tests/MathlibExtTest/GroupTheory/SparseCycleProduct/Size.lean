/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Size

namespace MathlibExt.GroupTheory.SparseCycleProduct

example {n : ℕ} (hn : 2 ^ 40 ≤ n) :
    ¬ (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 22) ≤
      Nat.card (ConjClasses.mk (1 : alternatingGroup (Fin n))).carrier := by
  intro h
  have ht := sparse (1 : alternatingGroup (Fin n)) (by rwa [Fintype.card_fin]) h
  change 256 * MetaMathlibExt.cycleQuotientCount (1 : Equiv.Perm (Fin n)) < _ at ht
  rw [MetaMathlibExt.cycleQuotientCount_one] at ht
  omega

end MathlibExt.GroupTheory.SparseCycleProduct
