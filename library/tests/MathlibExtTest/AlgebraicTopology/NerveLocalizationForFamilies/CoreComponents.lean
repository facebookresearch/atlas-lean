/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.CoreComponents

open CategoryTheory Opposite SSet
open MathlibExt.AlgebraicTopology QuasicategoricalModels NativeSZeroFoldModels
open scoped Simplicial

-- Essential surjectivity on vertices up to paths in the maximal core.
example {X Y : SSet} [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    (h : CategoricalWeakEquivalence f) (y : Y _⦋0⦌) :
    ∃ x, π₀.mk (coreVertex Y (f.app _ x)) = π₀.mk (coreVertex Y y) := by
  obtain ⟨a, ha⟩ := h.bijective_core.surjective (π₀.mk (coreVertex Y y))
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  exact ⟨x.val, ha⟩
