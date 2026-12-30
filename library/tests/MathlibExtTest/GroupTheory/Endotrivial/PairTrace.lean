/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.PairTrace

-- On the regular action there is no vanishing condition to check.
example {G k : Type} [Group G] [Field k] [Fintype G] (A : Matrix G G k)
    (ha : Endotrivial.Invariant G A) :
    A.mulVecLin ∈ LinearMap.range ((Endotrivial.translate k G G k).linHom
      (Endotrivial.translate k G G k)).norm := by
  exact ha.norm fun _ hg i _ h _ => (hg (mul_right_cancel (h.trans (one_mul i).symm))).elim
