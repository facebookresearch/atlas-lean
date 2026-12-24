/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.LabelCover
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-! # Tests for `CSLibExt.Complexity.PCP.LabelCover` -/

namespace CSLibExtTest.Complexity.PCP.LabelCover

open Cslib.Complexity.PCP

/-- One edge between one left and one right vertex, with the identity projection on `Bool`. -/
def oneEdge : LabelCoverInstance Unit Unit Unit Bool Bool :=
  ⟨fun _ => (), fun _ => (), fun _ => id⟩

/-- Two parallel edges between the same two vertices, with the projections `id` and `not` on
`Bool`: every labelling satisfies exactly one of them. -/
def parallelEdges : LabelCoverInstance Unit Unit Bool Bool Bool :=
  ⟨fun _ => (), fun _ => (), fun e b => xor e b⟩

/-! ### A single edge has value one -/

theorem value_oneEdge : oneEdge.value = 1 := by
  refine oneEdge.isGreatest_value.unique ⟨⟨(fun _ => true, fun _ => true), ?_⟩, ?_⟩
  · simp [LabelCoverInstance.satisfies_iff, oneEdge]
  · rintro x ⟨σ, rfl⟩
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Finite.card_subtype_le _

/-! ### Parallel edges are counted separately -/

-- Exactly one of the two parallel edges is satisfied by each labelling.
theorem card_satisfied_parallelEdges (f g : Unit → Bool) :
    Nat.card {e : Bool // parallelEdges.Satisfies f g e} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  have key : ∀ a b e : Bool, (xor e a = b ↔ e = xor a b) := by decide
  refine ⟨⟨xor (f ()) (g ()), (parallelEdges.satisfies_iff _ _ _).2 ((key _ _ _).2 rfl)⟩, ?_⟩
  rintro ⟨e, he⟩
  exact Subtype.ext ((key _ _ _).1 ((parallelEdges.satisfies_iff _ _ _).1 he))

-- The value is `1 / 2`, although each edge alone could be satisfied.
theorem value_parallelEdges : parallelEdges.value = 1 / 2 := by
  have hfrac : ∀ σ : (Unit → Bool) × (Unit → Bool),
      (Nat.card {e : Bool // parallelEdges.Satisfies σ.1 σ.2 e} : ℝ) / Fintype.card Bool =
        1 / 2 := by
    intro σ
    rw [card_satisfied_parallelEdges, Fintype.card_bool]
    norm_num
  refine parallelEdges.isGreatest_value.unique ⟨⟨(fun _ => true, fun _ => true), hfrac _⟩, ?_⟩
  rintro x ⟨σ, rfl⟩
  exact (hfrac σ).le

/-! ### Gap Label Cover -/

-- The single edge is a yes instance for completeness `c = 1`.
example (s : ℝ) : oneEdge ∈ (gapLabelCover Unit Unit Unit Bool Bool 1 s).1 := by
  simp [mem_gapLabelCover_fst, value_oneEdge]

-- The parallel edges form a no instance for soundness `s = 1/2`, and hence no yes instance for
-- completeness `c = 3/4`.
example : parallelEdges ∈ (gapLabelCover Unit Unit Bool Bool Bool (3 / 4) (1 / 2)).2 ∧
    parallelEdges ∉ (gapLabelCover Unit Unit Bool Bool Bool (3 / 4) (1 / 2)).1 := by
  have hno : parallelEdges ∈ (gapLabelCover Unit Unit Bool Bool Bool (3 / 4) (1 / 2)).2 := by
    simp [mem_gapLabelCover_snd, value_parallelEdges]
  refine ⟨hno, fun hyes => ?_⟩
  have hsc : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  exact Set.disjoint_left.1 (disjoint_gapLabelCover hsc) hyes hno

end CSLibExtTest.Complexity.PCP.LabelCover
