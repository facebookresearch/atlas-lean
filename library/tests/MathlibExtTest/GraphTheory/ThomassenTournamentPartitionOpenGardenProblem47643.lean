/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ThomassenTournamentPartitionOpenGardenProblem47643

namespace MathlibExtTest.GraphTheory.ThomassenTournamentPartitionOpenGardenProblem47643

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.GraphTheory.ThomassenTournamentPartitionOpenGardenProblem47643Wanted

example : ∃ g : ℕ, ∀ (n : ℕ) (T : Fin n → Fin n → Prop), IsTournament T →
    IsStronglyKConnectedOn T Finset.univ g → ∃ f : Fin n → Fin 2,
      IsStronglyKConnectedOn T (Finset.univ.filter fun v => f v = 0) 2 ∧
      IsStronglyKConnectedOn T (Finset.univ.filter fun v => f v = 1) 3 := by
  let k (i : Fin 2) : ℕ := if i = 0 then 2 else 3
  obtain ⟨g, hg⟩ := thomassenTournamentPartition_holds 2 (by decide) k
    (fun i => by dsimp [k]; split <;> decide)
  refine ⟨g, fun n T hT h => ?_⟩
  obtain ⟨f, hf⟩ := hg n T hT h
  exact ⟨f, hf 0, hf 1⟩

end MathlibExtTest.GraphTheory.ThomassenTournamentPartitionOpenGardenProblem47643
