/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem591

/-!
# Two consequences of Erdős Problem 591

Split the vertices into those below `ω` and the others. If the blue edges are those between the
two parts, a blue clique has at most two elements, so the theorem gives a red clique of full order
type. If instead the red edges are those between the two parts, a red clique is finite, so the
theorem gives a blue triangle.
-/

open Cardinal Ordinal MathlibExt.Combinatorics.ErdosProblem591Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem591

private abbrev W := (ω ^ ω ^ 2 : Ordinal.{0}).ToType

private noncomputable def part (x : W) : Bool := decide (x.toOrd < ω)

private noncomputable def crossing : SimpleGraph W where
  Adj x y := part x ≠ part y
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

private theorem mk_le_two {s : Set W} (hs : crossing.IsClique s) : #s ≤ 2 := by
  rw [← Cardinal.mk_bool]
  refine Cardinal.mk_le_of_injective (f := fun x : s => part x.val) fun x y he => ?_
  by_contra hne
  exact hs x.property y.property (fun h => hne (Subtype.ext h)) he

/-- The blue edges join the two parts: there is a red clique of full order type. -/
example : ∃ s, crossingᶜ.IsClique s ∧ typeLT s = ω ^ ω ^ 2 := by
  refine (conjecture_holds crossingᶜ crossing isCompl_compl.symm).resolve_right ?_
  rintro ⟨s, hs, hc⟩
  have h : (3 : Cardinal.{0}) ≤ 2 := hc ▸ mk_le_two hs
  exact absurd (by exact_mod_cast h : 3 ≤ 2) (by decide)

/-- The red edges join the two parts: there is a blue triangle. -/
example : ∃ s, crossingᶜ.IsClique s ∧ #s = 3 := by
  refine (conjecture_holds crossing crossingᶜ isCompl_compl).resolve_left ?_
  rintro ⟨s, hs, ht⟩
  have h1 : ℵ₀ ≤ #s := by
    rw [← Ordinal.card_type (· < · : s → s → Prop), ht, ← Ordinal.card_omega0]
    exact Ordinal.card_le_card (Ordinal.left_le_opow _ (pow_pos omega0_pos 2))
  exact absurd (h1.trans (mk_le_two hs)) (Cardinal.natCast_lt_aleph0 (n := 2)).not_ge

end MathlibExtTest.Combinatorics.ErdosProblem591
