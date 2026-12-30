/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit

import Mathlib.Tactic

/-!
# The product law on a disjoint union
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- On a union of disjoint sets the product law is the law of the union of independent samples at
the same rate on the two parts. -/
theorem pr_disjoint_union {α : Type*} [DecidableEq α] (ρ : ℝ) {E₁ E₂ : Finset α}
    (h : Disjoint E₁ E₂) : ∀ A : Finset α → Prop,
      pr (E₁ ∪ E₂) ρ A = ex E₁ ρ fun S₁ => pr E₂ ρ fun S₂ => A (S₁ ∪ S₂) := by
  induction E₁ using Finset.induction_on with
  | empty => intro A; simp [ex]
  | insert e E he ih =>
    intro A
    obtain ⟨h1, h2⟩ := disjoint_insert_left.mp h
    rw [insert_union, pr_insert (by rw [mem_union, not_or]; exact ⟨he, h1⟩), ex_insert he, ih h2,
      ih h2]
    simp only [insert_union]

end MathlibExt.GraphTheory.HamiltonCyclePacking
