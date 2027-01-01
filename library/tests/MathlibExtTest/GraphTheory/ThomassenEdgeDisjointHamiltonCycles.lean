/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCyclesOpenGardenProblem47031Wanted
open MathlibExt.GraphTheory.TournamentPaths

-- The closing arc is part of the cycle, even for the identity ordering.
example : ((2, 0) : Fin 3 × Fin 3) ∈ cycleArcs (Equiv.refl _) := by
  exact ⟨Fin.last 2, by simp⟩

-- Two labels cannot supply a Hamilton cycle in a tournament.
example {T : Fin 2 → Fin 2 → Prop} (ht : IsTournament T) (c : Equiv.Perm (Fin 2)) :
    ¬ IsHamiltonCycle T c := by
  intro h
  have h₁ : T (c 0) (c 1) := h 0
  have h₂ : T (c 1) (c 0) := h 1
  exact (ht.2 _ _ (c.injective.ne (by decide : (0 : Fin 2) ≠ 1))).mp h₁ h₂

-- The case of two cycles requires a common threshold and forbids shared directed arcs.
example : ∃ f : ℕ, ∀ (n : ℕ) (T : Fin n → Fin n → Prop), IsTournament T →
    IsStronglyKConnectedOn T Finset.univ f → ∃ a b, IsHamiltonCycle T a ∧
      IsHamiltonCycle T b ∧ Disjoint (cycleArcs a) (cycleArcs b) := by
  obtain ⟨f, h⟩ := thomassenHamiltonCycles_holds 2
  refine ⟨f, ?_⟩
  intro n T ht hc
  obtain ⟨c, hcyc, hdis⟩ := h n T ht hc
  exact ⟨c 0, c 1, hcyc _, hcyc _, hdis _ _ (by decide)⟩

-- Splitting all the way to singleton paths preserves the original vertex order.
example {V : Type} {R : V → V → Prop} {u v : V} (h : R u v) :
    ∃ C, Chains R C ∧ C.flatten = [u, v] ∧ C.length = 2 := by
  have hc : Chains R [[u, v]] := by
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    simp [h]
  exact split_cover hc (by simp) (by simp)

-- A locked pair survives when an interior vertex on its own path is removed.
example : Uses ([[0, 1], [3, 4]] : List (List ℕ)) 3 4 := by
  obtain h | h := pair_split (l := [0, 1]) (t := [3, 4]) (x := 2) (a := 3) (b := 4)
    (by decide) (by decide) ⟨[0, 1, 2], [], rfl⟩
  · exact ⟨_, List.mem_cons_self, h⟩
  · exact ⟨[3, 4], by simp, h⟩
