/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.TournamentPancyclic

open Finset Relation Digraph
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted (IsTournament)

-- The triangle 0 → 1 → 2 → 0 dominates 3, which dominates 4, which dominates the
-- triangle. Vertex 5 is a sink; the ambient six-vertex tournament is not strong.
private abbrev arc (i j : Fin 6) : Prop := i ≠ j ∧ (j = 5 ∨ i < 3 ∧ j < 3 ∧
  (i.val + 1) % 3 = j.val ∨ i < 3 ∧ j = 3 ∨ i = 3 ∧ j = 4 ∨ i = 4 ∧ j < 3)

private abbrev core : Finset (Fin 6) := univ.erase 5

private lemma tour : IsTournament arc := by unfold IsTournament; decide +kernel

private lemma core_strong : IsStronglyConnectedOn arc core := by
  have paths : ∀ a ∈ core, ∀ b ∈ core, a = b ∨ arc a b ∨
      ∃ c ∈ core, arc a c ∧ arc c b := by
    simp only [core, mem_erase, mem_univ, and_true]; decide +kernel
  intro a ha b hb
  obtain rfl | ab | ⟨c, hc, ac, cb⟩ := paths a ha b hb
  · exact .refl
  · exact .single ⟨ha, hb, ab⟩
  · exact .tail (.single ⟨ha, hc, ac⟩) ⟨hc, hb, cb⟩

example : ¬IsStronglyConnectedOn arc univ := by
  intro h
  obtain eq | ⟨v, step, _⟩ := (h 5 (mem_univ _) 0 (mem_univ _)).cases_head
  · exact (by decide : (5 : Fin 6) ≠ 0) eq
  · exact (by decide : ∀ v : Fin 6, ¬arc 5 v) v step.2.2

-- At every prescribed root in the proper strong subset, the cycle stays in that subset.
example (r : Fin 6) (hr : r ≠ 5) (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 5) :
    ∃ c : Fin k ↪ Fin 6, c ⟨0, by omega⟩ = r ∧ (∀ i, c i ≠ 5) ∧
      ∀ i, arc (c i) (c (finRotate k i)) := by
  obtain ⟨c, root, sub, arcs⟩ := moon_vertex_pancyclic tour core_strong
    (show r ∈ core by simpa using hr) lo (show k ≤ core.card by simpa [core] using hi)
  exact ⟨c, root, fun i => (mem_erase.mp (sub i)).1, arcs⟩

-- The triangle cannot be extended to a four-cycle just by inserting one vertex.
-- Any four-cycle on its three vertices and one outsider would give the outsider both
-- an incoming and an outgoing arc to the triangle, but neither outsider has both.
example (z : Fin 6) (hz : z ∈ core) (outside : 3 ≤ z.val) :
    ¬∃ a b : Fin 6, a < 3 ∧ b < 3 ∧ arc a z ∧ arc z b :=
  (by decide : ∀ z : Fin 6, z ∈ core → 3 ≤ z.val →
    ¬∃ a b : Fin 6, a < 3 ∧ b < 3 ∧ arc a z ∧ arc z b) z hz outside

-- An explicit four-cycle through 0 uses the detour through both outsiders.
example : let c : Fin 4 → Fin 6 := ![0, 3, 4, 2]
    Function.Injective c ∧ ∀ i, arc (c i) (c (finRotate 4 i)) := by decide +kernel

-- The sink prevents a Hamilton cycle: it must occur somewhere in every permutation.
example : ¬∃ c : Equiv.Perm (Fin 6), ∀ i, arc (c i) (c (finRotate 6 i)) := by
  rintro ⟨c, edges⟩
  obtain ⟨i, hi⟩ := c.surjective 5
  have e := edges i; rw [hi] at e; exact (by decide : ∀ v : Fin 6, ¬arc 5 v) _ e

-- Camion also applies directly when the five strong vertices are the whole vertex type.
example : let T (i j : Fin 5) := arc i.castSucc j.castSucc
    ∃ c : Equiv.Perm (Fin 5), ∀ i, T (c i) (c (finRotate 5 i)) := by
  dsimp only
  apply camion_hamiltonCycle (T := fun i j : Fin 5 => arc i.castSucc j.castSucc) _ _ (by decide)
  · unfold IsTournament; decide +kernel
  · intro a _ b _
    have paths : ∀ a b : Fin 5, a = b ∨ arc a.castSucc b.castSucc ∨
        ∃ c : Fin 5, arc a.castSucc c.castSucc ∧ arc c.castSucc b.castSucc := by decide +kernel
    obtain rfl | ab | ⟨c, ac, cb⟩ := paths a b
    · exact .refl
    · exact .single ⟨mem_univ _, mem_univ _, ab⟩
    · exact .tail (.single ⟨mem_univ _, mem_univ _, ac⟩) ⟨mem_univ _, mem_univ _, cb⟩
