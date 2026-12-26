/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.EdgeClasses

open CategoryTheory SSet SSet.HomotopyCategory
open MathlibExt.AlgebraicTopology.NerveLocalization
open scoped Simplicial

-- Keep an arbitrary choice of representatives for the two factors and their composite.
example {X : SSet} [Quasicategory X] {x y z : X _⦋0⦌}
    (a : mk x ⟶ mk y) (b : mk y ⟶ mk z) (g : X.Edge x z) (h : a ≫ b = homMk g) :
    ∃ (e : X.Edge x y) (f : X.Edge y z), homMk e = a ∧ homMk f = b ∧
      Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨e, rfl⟩ := exists_edge a
  obtain ⟨f, rfl⟩ := exists_edge b
  exact ⟨e, f, rfl, rfl, exists_triangle h⟩
