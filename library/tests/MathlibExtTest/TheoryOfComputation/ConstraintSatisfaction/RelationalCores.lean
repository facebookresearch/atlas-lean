/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.ConstraintSatisfaction.RelationalCores
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-! A loopless edge with a duplicated endpoint; the minimum map swaps its two image points. -/

namespace MathlibExtTest.TheoryOfComputation.RelationalCores

open MetaMathlibExt.Complexity.CSP

private abbrev A : FinRelStruct := ([2], 3, [[[0, 1], [1, 0], [2, 1], [1, 2], [0, 1]]])
private abbrev C : FinRelStruct := ([2], 2, [[[0, 1], [1, 0]]])
private def flip (x : ℕ) := if x = 1 then 0 else 1

private theorem wfA : StructWellFormed A := by unfold StructWellFormed SigWellFormed A; decide
private theorem wfC : StructWellFormed C := by unfold StructWellFormed SigWellFormed C; decide

private theorem minFlip : IsMinimumImageEndomorphism A flip := by
  refine ⟨by unfold IsHom A flip; decide, ?_⟩
  intro f hf
  have edge := hf.2.2 0 (by decide) [0, 1] (by decide)
  have ne : f 0 ≠ f 1 := by
    intro eq
    simp [eq] at edge; omega
  have sub : ({f 0, f 1} : Finset ℕ) ⊆ endomorphismImage A f := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_image.mpr ⟨0, by decide, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hy; exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
  calc (endomorphismImage A flip).card = 2 := by decide
       _ = ({f 0, f 1} : Finset ℕ).card := by simp [ne]
       _ ≤ _ := Finset.card_le_card sub

private theorem induced : IsInducedImage A C flip id := by
  refine ⟨wfC, rfl, ?_, ?_⟩
  · have im : endomorphismImage A flip = Finset.range 2 := by decide
    rw [im]; exact ⟨fun x hx => Finset.mem_range.mpr hx, fun _ _ _ _ h => h,
      fun x hx => ⟨x, Finset.mem_range.mp hx, rfl⟩⟩
  · intro s hs t _ inside
    have zero : s = 0 := by change s < 1 at hs; omega
    subst s
    simp only [List.map_id_fun, id_eq]
    change (t ∈ [[0, 1], [1, 0]]) ↔ t ∈ [[0, 1], [1, 0], [2, 1], [1, 2], [0, 1]]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
    · tauto
    · rintro (h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · subst t; exact (Nat.lt_irrefl 2 (inside 2 (by decide))).elim
      · subst t; exact (Nat.lt_irrefl 2 (inside 2 (by decide))).elim
      · exact Or.inl h

-- Minimality alone does not make flip a retraction: it exchanges both image elements.
example : flip (flip 0) ≠ flip 0 ∧ HasCore A C := by
  exact ⟨by decide, ((cores_of_finite_relational_structures A wfA).2.2 flip minFlip).2
    C id induced⟩

-- The factor map is only specified on the source carrier; total code behavior outside
-- it has no effect on either homomorphism claim.
example : HomomorphicallyEquivalent A C := by
  obtain ⟨back, k, forth, _⟩ := inducedImage_factorization wfA minFlip.1 induced
  exact ⟨⟨k, forth⟩, ⟨id, back⟩⟩

private def swap (x : ℕ) := if x = 0 then 1 else 0

-- On natural numbers swap is not injective; restricted to the two-element core it
-- has a homomorphic inverse. This exercises the automorphism clause at its actual domain.
example : ¬ Function.Injective swap ∧ IsAutomorphism C swap := by
  constructor
  · intro inj; exact (by decide : (1 : ℕ) ≠ 2) (inj (show swap 1 = swap 2 by decide))
  · have h : IsHom C C swap := by unfold IsHom C swap; decide
    apply ((cores_of_finite_relational_structures C wfC).1 swap h).mp
    refine ⟨h.1, ?_, ?_⟩
    · intro x hx y hy eq
      change x < 2 at hx; change y < 2 at hy
      interval_cases x <;> interval_cases y <;> first | rfl | cases eq
    · intro y hy; change y < 2 at hy
      interval_cases y
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩

-- The original three-point structure is not a core, even though the two-point induced
-- structure is one. Distinct vertices 0 and 2 have the same image under flip.
example : ¬ IsCore A ∧ IsCore C := by
  refine ⟨fun core => ?_, ((cores_of_finite_relational_structures A wfA).2.2 flip minFlip).2
    C id induced |>.2.1⟩
  exact (by decide : (0 : ℕ) ≠ 2) ((core flip minFlip.1).2.1
    (show 0 < A.2.1 by decide) (show 2 < A.2.1 by decide) (show flip 0 = flip 2 by decide))

-- A carrier permutation is not enough without relation preservation: swapping the
-- endpoints of a single directed edge sends that edge outside its relation table.
example : ¬ IsAutomorphism ([2], 2, [[[0, 1]]]) swap := by
  intro auto
  have impossible := auto.1.2.2 0 (by decide) [0, 1] (by decide)
  exact (by decide : [1, 0] ∉ ([[0, 1]] : List (List ℕ))) impossible

end MathlibExtTest.TheoryOfComputation.RelationalCores
