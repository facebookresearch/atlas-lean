/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TournamentErdosHajnalSixVertexAIMCombinatoricsProblem55
import MathlibExt.Combinatorics.BoundedVCErdosHajnal.WeightedUnitDistance
/-!
# Tests for the six-vertex tournament and its backedges
-/

namespace MathlibExtTest.Combinatorics.TournamentErdosHajnal

open MathlibExt.Combinatorics.TournamentErdosHajnalSixVertexAIMCombinatoricsProblem55Wanted
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open MathlibExt.Combinatorics.TournamentBackedge

private local instance instDecidableTStar : DecidableRel tStar := fun i j => by
  unfold tStar tStarBackArcs
  infer_instance

example : IsTournament tStar := by
  unfold IsTournament
  decide

example : ContainsTStar tStar := ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

private theorem strictOrder_avoids_star : ¬ ContainsTStar ((· < ·) : Fin 6 → Fin 6 → Prop) := by
  rintro ⟨f, _, h⟩
  have h₁ : f 0 < f 1 := (h 0 1).mp (by unfold tStar tStarBackArcs; decide)
  have h₂ : f 1 < f 3 := (h 1 3).mp (by unfold tStar tStarBackArcs; decide)
  have h₃ : f 3 < f 0 := (h 3 0).mp (by unfold tStar tStarBackArcs; decide)
  exact (h₁.trans h₂).not_gt h₃

example : (graph tStar).Adj 0 5 ∧ ¬ (graph tStar).Adj 1 5 := by
  rw [adj_iff_of_lt (by decide : (0 : Fin 6) < 5), adj_iff_of_lt (by decide : (1 : Fin 6) < 5)]
  unfold tStar tStarBackArcs
  decide

example : IsTransitiveOn tStar {0, 1, 2} ∧ IsTransitiveOn tStar {3, 4, 5} := by
  constructor <;> unfold IsTransitiveOn <;> decide

-- Use the promoted theorem with a genuine six-vertex host, not a vacuous size restriction.
example : ∃ ε : ℝ, 0 < ε ∧ ∃ S : Finset (Fin 6),
    IsTransitiveOn (· < ·) S ∧ (6 : ℝ) ^ ε ≤ S.card := by
  obtain ⟨ε, hε, h⟩ := tStarErdosHajnal_holds
  have ht : IsTournament (n := 6) (· < ·) := by unfold IsTournament; decide
  exact ⟨ε, hε, h 6 (· < ·) ht strictOrder_avoids_star⟩

open MathlibExt.Combinatorics.UnitDistance

-- The square has four undirected edges. Giving a set weight one plus its size makes the
-- two bottom edges have weight one each and the two top edges weight two each.
example : ∑ a : Fin 2, (bases a Finset.univ).card = 4 := by decide

example : ∑ a : Fin 2, ∑ s ∈ bases a Finset.univ,
    min (s.card + 1) ((insert a s).card + 1) = 6 := by decide

end MathlibExtTest.Combinatorics.TournamentErdosHajnal
