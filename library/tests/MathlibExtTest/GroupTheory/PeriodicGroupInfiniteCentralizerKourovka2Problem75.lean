/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicGroupInfiniteCentralizerKourovka2Problem75

open MathlibExt.GroupTheory.PeriodicGroupInfiniteCentralizerKourovka2Problem75Wanted

-- Recover the counterexample with finiteness asserted for every non-identity element.
example : ∃ (G : Type) (_ : Group G), IsMulTorsion G ∧
    ∃ 𝓕 : Set (Subgroup G), 𝓕.Infinite ∧ (∀ H ∈ 𝓕, Finite H) ∧ (⨅ H ∈ 𝓕, H) ≠ ⊥ ∧
      ∀ g : G, g ≠ 1 → (Subgroup.centralizer {g} : Set G).Finite := by
  by_contra h
  apply periodicGroupHasInfiniteCentralizer_refuted
  rintro G inst per ⟨𝓕, hinf, hfin, hmeet⟩
  by_contra hn
  exact h ⟨G, inst, per, 𝓕, hinf, hfin, hmeet, fun g hg =>
    Classical.byContradiction fun hf => hn ⟨g, hg, hf⟩⟩
