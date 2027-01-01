/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Exponent

/-!
# Tripling or density assuming `|A|² ≤ C |A⁴|`.
-/

open MetaMathlibExt.SpecialLinearGrowth
open scoped Pointwise

example {G : Type} [Group G] [Fintype G] [DecidableEq G] (C : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset G, A⁻¹ = A → 1 ∈ A →
      Subgroup.closure (A : Set G) = ⊤ → A.card ^ 2 ≤ C * (A ^ 4).card →
        (A.card : ℝ) ^ (1 + δ) ≤ (A ^ 3).card ∨
          (Fintype.card G : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ A.card := by
  obtain ⟨δ,hδ,all⟩ := uniform_exponent 1 1 1 4 0 C 0 (by decide) (by decide) (1 / 2)
    (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro A symm one gen bound
  exact all G A symm one gen (fun _ => Or.inl (by simpa using bound))
