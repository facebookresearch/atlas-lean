/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PronormalSubgroup

/-! # Tests for `MathlibExt.GroupTheory.PronormalSubgroup` -/

namespace MathlibExtTest.GroupTheory.PronormalSubgroup

open MathlibExt.GroupTheory.HallMaximalPronormalSecondMaximalKourovka19Problem109Wanted

/-- The defining condition of a pronormal subgroup. -/
example {G : Type} [Group G] (H : Subgroup G) : IsPronormal H ↔
    ∀ g : G, ∃ x ∈ H ⊔ H.map (MulAut.conj g).toMonoidHom,
      H.map (MulAut.conj x).toMonoidHom = H.map (MulAut.conj g).toMonoidHom := Iff.rfl

end MathlibExtTest.GroupTheory.PronormalSubgroup
