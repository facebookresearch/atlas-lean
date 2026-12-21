/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NilpotentAutomorphismGroupIsomorphism

/-!
# Extracting witnesses from the refutation of Kourovka 4.49

The public theorem gives a pair satisfying all three group hypotheses whose automorphism groups,
but not the groups themselves, are isomorphic. No private construction is needed to use it.
-/

open MathlibExt.GroupTheory.NilpotentAutomorphismGroupIsomorphismKourovka4Problem49Wanted

example : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    Group.FG G ∧ Group.FG H ∧ Group.IsNilpotent G ∧ Group.IsNilpotent H ∧
    (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧ (∀ h : H, h ≠ 1 → ¬ IsOfFinOrder h) ∧
    Nonempty (MulAut G ≃* MulAut H) ∧ ¬ Nonempty (G ≃* H) := by
  by_contra hn
  apply isomorphicAutomorphismGroupsImplyIsomorphic_refuted
  intro G H iG iH fgG fgH nilG nilH tfG tfH hAut
  by_contra hIso
  exact hn ⟨G, H, iG, iH, fgG, fgH, nilG, nilH, tfG, tfH, hAut, hIso⟩
