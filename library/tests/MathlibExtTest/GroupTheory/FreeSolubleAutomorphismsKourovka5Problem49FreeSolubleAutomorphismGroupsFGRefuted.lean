/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49FreeSolubleAutomorphismGroupsFGRefuted

/-! # Tests for finite generation of free soluble automorphism groups -/

namespace MathlibExtTest.GroupTheory
namespace FreeSolubleAutomorphismsKourovka5Problem49FreeSolubleAutomorphismGroupsFGRefuted

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
  (FreeSolubleGroup)
open MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49Wanted
  (freeSolubleAutomorphismGroupsFG_refuted)

example : ∃ m n : ℕ, ∀ S : Finset (MulAut (FreeSolubleGroup m n)),
    ∃ f, f ∉ Subgroup.closure (S : Set (MulAut (FreeSolubleGroup m n))) := by
  classical
  by_contra! h
  apply freeSolubleAutomorphismGroupsFG_refuted
  intro m n
  obtain ⟨S, hS⟩ := h m n
  exact Group.fg_iff.mpr ⟨S, top_unique (fun f _ ↦ hS f), S.finite_toSet⟩

end FreeSolubleAutomorphismsKourovka5Problem49FreeSolubleAutomorphismGroupsFGRefuted
end MathlibExtTest.GroupTheory
