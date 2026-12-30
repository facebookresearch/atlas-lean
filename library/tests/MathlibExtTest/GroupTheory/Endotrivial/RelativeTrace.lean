/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.RelativeTrace

-- When the testing subgroup is trivial there are no fixed blocks to check.
example {G X k : Type} [Group G] [MulAction G X] [Field k] [Fintype X]
    (H : Subgroup G) [Fintype H] (hi : ((⊥ : Subgroup G).relIndex H : k) ≠ 0)
    (A : Matrix X X k) (ha : Endotrivial.Invariant H A) :
    A.mulVecLin ∈ LinearMap.range ((Endotrivial.translate k H X k).linHom
      (Endotrivial.translate k H X k)).norm :=
  Endotrivial.relative_norm hi A ha fun _ hd hn => (hn (le_bot_iff.mp hd)).elim
