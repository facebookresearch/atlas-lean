/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HighlyTransitiveRationalsHomeomorphisms
import Mathlib.Tactic.Push

open MathlibExt.GroupTheory.HighlyTransitiveRationalsHomeomorphismsKourovka5Problem40Wanted

-- The same action works against every identification; the discontinuous element
-- may depend on the identification.
example : ∃ (G : Type) (_instG : Group G), Countable G ∧
    ∃ (Ω : Type) (_act : MulAction G Ω), FaithfulSMul G Ω ∧ Infinite Ω ∧
      (∀ k : ℕ, MulAction.IsMultiplyPretransitive G Ω k) ∧
      (∀ g : G, g ≠ 1 → {p : Ω | g • p ≠ p}.Infinite) ∧
      ∀ e : Ω ≃ ℚ, ∃ g : G, {p : Ω | g • p ≠ p}.Infinite ∧
        ¬ Continuous fun q : ℚ ↦ e (g • e.symm q) := by
  have h := highlyTransitiveActsByHomeomorphismsOfRationals_refuted
  unfold highlyTransitiveActsByHomeomorphismsOfRationals at h
  push Not at h
  obtain ⟨G, instG, hc, Ω, act, hf, hi, ht, hm, hbad⟩ := h
  refine ⟨G, instG, hc, Ω, act, hf, hi, ht, hm, fun e ↦ ?_⟩
  obtain ⟨g, hg⟩ := hbad e
  refine ⟨g, hm g ?_, hg⟩
  rintro rfl
  apply hg
  simp only [one_smul, e.apply_symm_apply]
  exact continuous_id
