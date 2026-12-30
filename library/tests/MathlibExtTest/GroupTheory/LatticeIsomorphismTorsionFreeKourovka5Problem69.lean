/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LatticeIsomorphismTorsionFreeKourovka5Problem69

/-!
# A counterexample to Kourovka 5.69

Recover both group hypotheses and the failure of every proposed inducing isomorphism
from the public refutation.
-/

namespace MathlibExt.GroupTheory.LatticeIsomorphismTorsionFreeKourovka5Problem69Wanted

example : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    (∀ g : G, IsOfFinOrder g → g = 1) ∧ (∀ h : H, IsOfFinOrder h → h = 1) ∧
    (∀ g : G, (Subgroup.zpowers g).Normal → g = 1) ∧
    (∀ h : H, (Subgroup.zpowers h).Normal → h = 1) ∧
    ∃ φ : Subgroup G ≃o Subgroup H, ∀ f : G ≃* H, ∃ K : Subgroup G,
      φ K ≠ K.map f.toMonoidHom := by
  have hn := latticeIsomorphismInduced_refuted
  unfold latticeIsomorphismInduced at hn
  push Not at hn
  obtain ⟨G, H, gG, gH, htG, htH, hnG, hnH, φ, hφ⟩ := hn
  exact ⟨G, H, gG, gH, fun g h => by_contra fun hg => htG g hg h,
    fun h h' => by_contra fun hh => htH h hh h', hnG, hnH, φ, hφ⟩

end MathlibExt.GroupTheory.LatticeIsomorphismTorsionFreeKourovka5Problem69Wanted
