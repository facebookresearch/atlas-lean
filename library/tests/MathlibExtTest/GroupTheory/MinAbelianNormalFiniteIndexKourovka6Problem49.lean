/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinAbelianNormalFiniteIndexKourovka6Problem49

/-! Consequences of the failure of inheritance for abelian normal subgroups. -/

open MathlibExt.GroupTheory.MinAbelianNormalFiniteIndexKourovka6Problem49Wanted

example :
    ∃ (G : Type) (_ : Group G),
      (∀ N : ℕ → Subgroup G,
        (∀ n, (N n).Normal ∧ ∀ a ∈ N n, ∀ b ∈ N n, a * b = b * a) → ¬ StrictAnti N) ∧
      ∃ H : Subgroup G, H.FiniteIndex ∧
        ∃ N : ℕ → Subgroup H,
          (∀ n, (N n).Normal ∧ ∀ a ∈ N n, ∀ b ∈ N n, a * b = b * a) ∧
          StrictAnti N ∧ ∀ n, ∃ a ∈ N n, a ∉ N (n + 1) := by
  have h := minAbelianNormalInheritedFiniteIndex_refuted
  simp only [minAbelianNormalInheritedFiniteIndex, not_forall, not_not] at h
  obtain ⟨G, inst, hG, H, hH, N, hN, hanti⟩ := h
  refine ⟨G, inst, hG, H, hH, N, hN, hanti, fun n => ?_⟩
  have hstep : ¬ N n ≤ N (n + 1) := not_le_of_gt (hanti (Nat.lt_succ_self n))
  change ¬ (∀ ⦃a : H⦄, a ∈ N n → a ∈ N (n + 1)) at hstep
  simpa only [not_forall, not_imp, exists_prop] using hstep
