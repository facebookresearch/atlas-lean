/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Counting unordered pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- If each vertex of `X` has at least `m` eligible partners and all corresponding unordered pairs
lie in `F`, then `#X * m ≤ 2 * #F`. -/
theorem card_star_pairs_le {α : Type*} {F : Finset (Sym2 α)} (X : Finset α)
    (Y : α → Finset α) (m : ℕ) (h : ∀ x ∈ X, m ≤ #(Y x)) (hF : ∀ x ∈ X, ∀ y ∈ Y x, s(x, y) ∈ F) :
    #X * m ≤ 2 * #F := by
  classical
  have h1 : #X * m ≤ #(X.sigma Y) := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum h
  refine h1.trans (card_le_mul_card_image_of_maps_to (f := fun a : Σ _ : α, α => s(a.1, a.2))
    (fun a ha => ?_) 2 fun e _ => ?_)
  · obtain ⟨h2, h3⟩ := mem_sigma.mp ha
    exact hF _ h2 _ h3
  · induction e with | _ x y
    refine (card_le_card (t := {⟨x, y⟩, ⟨y, x⟩}) fun a ha => ?_).trans card_le_two
    rw [mem_insert, mem_singleton]
    rcases Sym2.eq_iff.mp (mem_filter.mp ha).2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl (Sigma.ext h2 (heq_of_eq h3))
    · exact .inr (Sigma.ext h2 (heq_of_eq h3))

end MathlibExt.GraphTheory.HamiltonCyclePacking
