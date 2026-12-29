/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFLabelBaseChange

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

example {X T Y : Scheme.{u}} (f : T ⟶ X) [HasInverseImage f] {A : MonoidSheaf X}
    (q : Y ⟶ T) (b : Representative ((monoidPullback f).obj A) q) (y : Y) :
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∃ s : Representative A ((a ≫ q) ≫ f),
        ∀ t : Representative A ((a ≫ q) ≫ f), (t.image f _).Related (b.pull a rfl) →
          ∀ z : Z, ∃ (W : Scheme.{u}) (i : W ⟶ Z), Etale i ∧ z ∈ Set.range i ∧
            (s.pull i rfl).Related (t.pull i rfl) := by
  obtain ⟨Z, a, ha, hy, s, hs⟩ := b.local_source f q y
  exact ⟨Z, a, ha, hy, s, fun _ h => Representative.local_related f _ (hs.trans h.symm)⟩
