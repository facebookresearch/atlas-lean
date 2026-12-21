/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted

/-!
# Tests for `gpcp_linearTimeEquivalent_restricted`

Corollaries exercising each conjunct: the forward templates land in restricted instances with
the same number of pairs and equivalent solvability, so bounded GPCP reduces to bounded
restricted GPCP; the reverse templates fix restricted instances; both work bounds are linear.
-/

namespace MathlibExtTest.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted

open MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted

/-- Every instance has an equivalent restricted instance with the same number of pairs. -/
example {G : Type*} [Group G] {k : ℕ} (A : Fin k → G)
    (hA : Subgroup.closure (Set.range A) = ⊤) (i : Instance k) :
    ∃ j : RestrictedInstance k, pairCount j.val = pairCount i ∧ (gpcp A i ↔ gpcp A j.val) := by
  obtain ⟨t, _, _, ht, _, hiff⟩ := gpcp_linearTimeEquivalent_restricted
  exact ⟨⟨applyTemplates t i, (ht k i).1⟩, (ht k i).2.1, hiff G k A hA i⟩

/-- The normalization applies to every bounded restriction `gpcpAtMost A n`. -/
example {G : Type*} [Group G] {k : ℕ} (A : Fin k → G)
    (hA : Subgroup.closure (Set.range A) = ⊤) (n : ℕ) :
    ∃ t : Templates, ∀ i : Instance k, IsRestricted (applyTemplates t i) ∧
      (gpcpAtMost A n i ↔ gpcpAtMost A n (applyTemplates t i)) := by
  obtain ⟨t, _, _, ht, _, hiff⟩ := gpcp_linearTimeEquivalent_restricted
  refine ⟨t, fun i => ⟨(ht k i).1, ?_⟩⟩
  unfold gpcpAtMost
  rw [(ht k i).2.1, hiff G k A hA i]

/-- Some templates act as the identity on restricted instances, with linear work. -/
example : ∃ u : Templates, ∃ c : ℕ, ∀ (k : ℕ) (j : RestrictedInstance k),
    applyTemplates u j.val = j.val ∧
      templateWork u (pairCount j.val) ≤ c * (pairCount j.val + 1) := by
  obtain ⟨_, u, c, _, hu, _⟩ := gpcp_linearTimeEquivalent_restricted.{0}
  exact ⟨u, c, hu⟩

/-- Forward and reverse templates share one linear constant on every instance. -/
example : ∃ t u : Templates, ∃ c : ℕ, ∀ (k : ℕ) (j : RestrictedInstance k),
    templateWork t (pairCount j.val) + templateWork u (pairCount j.val) ≤
      2 * c * (pairCount j.val + 1) := by
  obtain ⟨t, u, c, ht, hu, _⟩ := gpcp_linearTimeEquivalent_restricted.{0}
  refine ⟨t, u, c, fun k j => ?_⟩
  have h₁ := (ht k j.val).2.2
  have h₂ := (hu k j).2
  rw [Nat.mul_assoc, Nat.two_mul]
  exact Nat.add_le_add h₁ h₂

/-- A concrete substitution: the template `x₀ x₁⁻¹` on two signed words. -/
example : substitute (k := 2) [((0 : Fin 2), true), (1, false)]
    ![[(0, true)], [(1, true), (0, true)]] =
    [(0, true), (0, false), (1, false)] := by
  decide

end MathlibExtTest.GroupTheory.GroupGeneralizedPostCorrespondenceGpcpLinearTimeEquivalentRestricted
