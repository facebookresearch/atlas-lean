/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.EffectiveEpiFamily

/-! # Consumers of supplied pullbacks of small effective sheaf families -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.Sites.EffectiveEpiFamilyTests

universe k w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.Subcanonical] [HasSheafify J (Type (max u v w))]
  {I : Type k} [Small.{max u v w} I]
  (U : I → Sheaf J (Type (max u v w))) (X : Sheaf J (Type (max u v w)))
  (p : ∀ i, U i ⟶ X) (hp : EffectiveEpiFamily U p)
  {Y : Sheaf J (Type (max u v w))} (f : Y ⟶ X)
  (Q : I → Sheaf J (Type (max u v w))) (a : ∀ i, Q i ⟶ U i) (q : ∀ i, Q i ⟶ Y)
  (hQ : ∀ i, IsPullback (a i) (q i) (p i) f)

-- The supplied squares, not the category's selected pullback objects, determine this family.
example : EffectiveEpiFamily Q q :=
  GrothendieckTopology.effectiveEpiFamily_pullback_of_isPullback J U X p hp f Q a q hQ

example (W : Sheaf J (Type (max u v w))) (m n : Y ⟶ W)
    (h : ∀ i, q i ≫ m = q i ≫ n) : m = n := by
  let _ := GrothendieckTopology.effectiveEpiFamily_pullback_of_isPullback J U X p hp f Q a q hQ
  exact EffectiveEpiFamily.hom_ext Q q m n h

end MathlibExtTest.CategoryTheory.Sites.EffectiveEpiFamilyTests
