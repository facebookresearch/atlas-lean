/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.ElementarilyEquivalentNilpotentGroupsKourovka1Problem26

/-!
# Kourovka 1.26 in terms of satisfaction of individual sentences
-/

open FirstOrder Language
open MathlibExt.ModelTheory.ElementarilyEquivalentNilpotentGroupsKourovka1Problem26Wanted

attribute [local instance] groupLanguageStructure

example : ∃ (G H : Type) (_ : Group G) (_ : Group H),
    Group.FG G ∧ Group.FG H ∧ Group.IsNilpotent G ∧ Group.IsNilpotent H ∧
    (∀ φ : groupLanguage.Sentence, G ⊨ φ ↔ H ⊨ φ) ∧ IsEmpty (G ≃* H) := by
  by_contra h
  apply elemEquivFGNilpotentGroupsIsomorphic_refuted
  intro G H g h' fg fh ng nh he
  by_contra hn
  exact h ⟨G, H, g, h', fg, fh, ng, nh, elementarilyEquivalent_iff.mp he,
    not_nonempty_iff.mp hn⟩
