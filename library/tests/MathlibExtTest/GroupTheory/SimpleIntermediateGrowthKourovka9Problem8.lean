/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.GroupTheory.SimpleIntermediateGrowthKourovka9Problem8

/-! # Tests for the finitely generated simple group of intermediate growth -/

namespace MathlibExtTest.SimpleIntermediateGrowthKourovka9Problem8

open MathlibExt.GroupTheory.SimpleIntermediateGrowthKourovka9Problem8Wanted

-- The group is infinite, and none of its finite generating families has polynomial growth.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsSimpleGroup G ∧ Infinite G ∧
    ∀ (κ : Type) [Finite κ] (Q : Group.Generators G κ), ¬ Q.HasPolynomialGrowth := by
  obtain ⟨G, hG, ι, hι, P, hsimple, hpoly, -⟩ := existsSimpleIntermediateGrowth_holds
  refine ⟨G, hG, ?_, hsimple, ?_, fun κ _ Q hQ => hpoly ((P.hasPolynomialGrowth_iff Q).2 hQ)⟩
  · exact Group.fg_iff.2 ⟨_, P.closure_eq_top, Set.finite_range _⟩
  · by_contra h
    have : Finite G := not_infinite_iff_finite.1 h
    exact hpoly P.hasPolynomialGrowth_of_finite

-- The growth is eventually below exponentials with base close to one.
example : ∃ (G : Type) (_ : Group G) (ι : Type) (_ : Finite ι) (P : Group.Generators G ι),
    IsSimpleGroup G ∧ ∀ᶠ n in Filter.atTop, (P.growth n : ℝ) ≤ (1001 / 1000) ^ n := by
  obtain ⟨G, hG, ι, hι, P, hsimple, -, hexp⟩ := existsSimpleIntermediateGrowth_holds
  exact ⟨G, hG, ι, hι, P, hsimple, hexp _ (by norm_num)⟩

end MathlibExtTest.SimpleIntermediateGrowthKourovka9Problem8
