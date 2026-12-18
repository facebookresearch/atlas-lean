/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GameTheory.SnortFirework
import all MathlibExt.GraphTheory.SnortOppositionsExistsLargeTreeSnortSecondPlayerWins

/-!
# Tests for fireworks in Snort

The theorem is applied to two isolated vertices and to two disjoint edges; on the smallest
firework the game tree is also searched directly. Two examples show that hypotheses are needed.
On two disjoint paths with three vertices, take two vertices at infinite distance such that the
first player, having coloured the first while the second player coloured the second, loses when
moving next, but the second player would win when moving next: they form no response pair, and
the first player wins Snort on the `n`-firework for `n` the number of vertices, although the
second player wins Snort on the graph itself. On a path with three vertices, the two ends form a
response pair but are at distance `2`, and the first player wins Snort on the `n`-firework for
`n` the number of vertices.
-/

namespace MathlibExtTest.GameTheory
namespace SnortFirework

open MetaMathlibExt

-- Vertices with different labels, for a labelling constant along edges, are not connected.
theorem edist_eq_top_of_label {V α : Type*} {G : SimpleGraph V} (p : V → α)
    (hp : ∀ x y, G.Adj x y → p x = p y) {u v : V} (huv : p u ≠ p v) : G.edist u v = ⊤ := by
  apply SimpleGraph.edist_eq_top_of_not_reachable
  rintro ⟨w⟩
  apply huv
  clear huv
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hp _ _ h).trans ih

/-! ## Two isolated vertices -/

example : IsSnortResponsePair (⊥ : SimpleGraph (Fin 2)) 0 1 := by
  unfold IsSnortResponsePair
  decide

-- On an edge the reply is adjacent to the first move, so there is no response pair.
example : ¬ IsSnortResponsePair (⊤ : SimpleGraph (Fin 2)) 0 1 := by
  unfold IsSnortResponsePair
  decide

theorem bot_edist : 3 ≤ (⊥ : SimpleGraph (Fin 2)).edist 0 1 := by
  rw [edist_eq_top_of_label id (fun x y h => absurd h (by simp)) (by decide)]
  exact le_top

-- Every firework of two isolated vertices is two disjoint stars.
example (n : ℕ) (hn : 2 ≤ n) : SnortSecondPlayerWins (firework (⊥ : SimpleGraph (Fin 2)) 0 1 n) :=
  snortSecondPlayerWins_firework _ 0 1 (by unfold IsSnortResponsePair; decide) bot_edist n
    (by simpa using hn)

-- The same outcome by a search of the game tree of the 2-firework, on six vertices.
example : SnortSecondPlayerWins (firework (⊥ : SimpleGraph (Fin 2)) 0 1 2) := by
  unfold SnortSecondPlayerWins
  decide

/-! ## Two disjoint edges -/

/-- Two disjoint edges, `0 - 1` and `2 - 3`. -/
def twoEdges : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4))

instance : DecidableRel twoEdges.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _))

theorem twoEdges_edist : 3 ≤ twoEdges.edist 0 2 := by
  rw [edist_eq_top_of_label (fun x : Fin 4 => decide ((x : ℕ) < 2)) (by decide) (by decide)]
  exact le_top

example (n : ℕ) (hn : 4 ≤ n) : SnortSecondPlayerWins (firework twoEdges 0 2 n) :=
  snortSecondPlayerWins_firework _ 0 2 (by unfold IsSnortResponsePair; decide) twoEdges_edist n
    (by simpa using hn)

/-! ## One order is not enough -/

/-- Two disjoint paths with three vertices, `0 - 1 - 2` and `3 - 4 - 5`. -/
def twoPaths : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y =>
    (x, y) ∈ ([(0, 1), (1, 2), (3, 4), (4, 5)] : List (Fin 6 × Fin 6))

instance : DecidableRel twoPaths.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _))

theorem twoPaths_edist : 3 ≤ twoPaths.edist 0 4 := by
  rw [edist_eq_top_of_label (fun x : Fin 6 => decide ((x : ℕ) < 3)) (by decide) (by decide)]
  exact le_top

-- The second player wins Snort on the two paths.
theorem twoPaths_secondPlayerWins : SnortSecondPlayerWins twoPaths := by
  unfold SnortSecondPlayerWins
  decide

-- After the first player colours the end `0` and the second the centre `4`, the first player,
-- to move, loses, but the second player, to move, would win: `(0, 4)` is no response pair.
theorem twoPaths_one_order : snortMoverWins twoPaths (Fintype.card (Fin 6) - 2) {0} {4} = false ∧
    snortMoverWins twoPaths (Fintype.card (Fin 6) - 2) {4} {0} = true := by
  decide

example : ¬ IsSnortResponsePair twoPaths 0 4 := by
  unfold IsSnortResponsePair
  decide

-- The first player wins Snort on the 6-firework of the two paths at `(0, 4)` by colouring `4`;
-- each answer leaves a position in which the second player's moves are outnumbered by moves
-- only the first player can make.
theorem twoPaths_firework : ¬ SnortSecondPlayerWins (firework twoPaths 0 4 6) := by
  unfold SnortSecondPlayerWins
  rw [Bool.not_eq_false, show Fintype.card (Fin 6 ⊕ (Fin 6 × Bool)) = 17 + 1 from rfl]
  apply (winning_iff _ 17 _ _).mpr
  refine ⟨Sum.inl 4, by decide, by decide, by decide, ?_⟩
  apply (losing_iff _ 16 _ _).mpr
  intro y _ hy hyadj
  apply (winning_iff _ 15 _ _).mpr
  rcases y with a | ⟨i, c⟩
  · fin_cases a
    · -- The second player colours `0`: the first colours `2`, which kills `1`.
      refine ⟨Sum.inl 2, by decide, by decide, by decide, ?_⟩
      exact loses_of_count _ 15 _ _ (by decide) (by decide)
    · -- The second player colours `1`: the first colours a leaf of `0`, which kills `0`.
      refine ⟨Sum.inr (0, false), by decide, by decide, by decide, ?_⟩
      exact loses_of_count _ 15 _ _ (by decide) (by decide)
    · -- The second player colours `2`: the first colours `0`, with all of its leaves.
      refine ⟨Sum.inl 0, by decide, by decide, by decide, ?_⟩
      exact loses_of_count _ 15 _ _ (by decide) (by decide)
    · exact absurd (hyadj _ (Finset.mem_singleton_self _)) (by decide)
    · exact absurd (Finset.mem_singleton_self _) hy
    · exact absurd (hyadj _ (Finset.mem_singleton_self _)) (by decide)
  · cases c
    · -- The second player colours a leaf of `0`: the first colours another one.
      fin_cases i
      all_goals
        first
        | exact ⟨Sum.inr (1, false), by decide, by decide, by decide,
            loses_of_count _ 15 _ _ (by decide) (by decide)⟩
        | exact ⟨Sum.inr (0, false), by decide, by decide, by decide,
            loses_of_count _ 15 _ _ (by decide) (by decide)⟩
    · -- A leaf of `4` is adjacent to the first player's vertex.
      exact (hyadj _ (Finset.mem_singleton_self _)
        ((fw_adj_leaf twoPaths 0 4 6 i true _).mpr rfl)).elim

-- So the theorem fails when only the first player, moving next after the two moves, is known to
-- lose, even when the second player wins Snort on the graph and `n` is its number of vertices.
example : ¬ ∀ (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (u v : Fin 6),
    SnortSecondPlayerWins G → u ≠ v → ¬ G.Adj u v →
      snortMoverWins G (Fintype.card (Fin 6) - 2) {u} {v} = false → 3 ≤ G.edist u v →
        ∀ n, Fintype.card (Fin 6) ≤ n → ∀ [DecidableRel (firework G u v n).Adj],
          SnortSecondPlayerWins (firework G u v n) := fun h =>
  twoPaths_firework (h twoPaths 0 4 twoPaths_secondPlayerWins (by decide) (by decide)
    twoPaths_one_order.1 twoPaths_edist 6 le_rfl)

/-! ## Distance two -/

/-- The path `1 - 0 - 2`. -/
def path3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(0, 1), (0, 2)] : List (Fin 3 × Fin 3))

instance : DecidableRel path3.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _))

-- Once the two ends are coloured by different players, the centre is adjacent to both, so the
-- player to move has no move: the ends form a response pair.
theorem path3_pair : IsSnortResponsePair path3 1 2 := by
  unfold IsSnortResponsePair
  decide

theorem path3_edist : path3.edist 1 2 ≤ 2 := by
  simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons (show path3.Adj 1 0 by decide)
    (SimpleGraph.Walk.cons (show path3.Adj 0 2 by decide) SimpleGraph.Walk.nil))

-- The first player wins Snort on the 3-firework of the path at its ends by colouring the
-- centre, which both hubs are adjacent to; a search of the game tree, on nine vertices.
theorem path3_firework : ¬ SnortSecondPlayerWins (firework path3 1 2 3) := by
  unfold SnortSecondPlayerWins
  decide

-- So the theorem needs the distance to be at least `3`.
example : ¬ ∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (u v : Fin 3),
    IsSnortResponsePair G u v → ∀ n, Fintype.card (Fin 3) ≤ n →
      ∀ [DecidableRel (firework G u v n).Adj], SnortSecondPlayerWins (firework G u v n) :=
  fun h => path3_firework (h path3 1 2 path3_pair 3 le_rfl)

end SnortFirework
end MathlibExtTest.GameTheory
