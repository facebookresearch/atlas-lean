/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubicDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubic

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode]

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The path `0 - 1 - 2` with a fourth, isolated vertex `3`. -/
private abbrev pathAndPoint : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The straight-line drawing of `square` used below. -/
private def squarePoint : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (4, 4)
  | 3 => (0, 4)

/-- The ordered adjacent pairs of `square`. -/
private theorem square_adj_cases {a b : Fin 4} (h : (Graph square).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 3) := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `squarePoint`, edges at `0` meet other edges only at shared ends. -/
private theorem square_segments_0 (w x y : Fin 4)
    (hvw : (Graph square).Adj 0 w) (hxy : (Graph square).Adj x y)
    (hne : ({0, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 0) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 0, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, rfl⟩
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne

/-- In `squarePoint`, edges at `1` meet other edges only at shared ends. -/
private theorem square_segments_1 (w x y : Fin 4)
    (hvw : (Graph square).Adj 1 w) (hxy : (Graph square).Adj x y)
    (hne : ({1, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 1) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 1, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `squarePoint`, edges at `2` meet other edges only at shared ends. -/
private theorem square_segments_2 (w x y : Fin 4)
    (hvw : (Graph square).Adj 2 w) (hxy : (Graph square).Adj x y)
    (hne : ({2, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 2) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 2, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ |
      ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `squarePoint`, edges at `3` meet other edges only at shared ends. -/
private theorem square_segments_3 (w x y : Fin 4)
    (hvw : (Graph square).Adj 3 w) (hxy : (Graph square).Adj x y)
    (hne : ({3, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 3) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 3, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, rfl⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)

/-- `square` is planar: in `squarePoint`, different edges meet only at shared ends. -/
private theorem square_planar : (Graph square).IsPlanar := by
  have hinj : Function.Injective squarePoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [squarePoint, Prod.ext_iff]
  refine Or.inr ⟨squarePoint, hinj, fun v w h => hinj.ne ((Graph square).ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact square_segments_0 w x y hvw hxy hne
  · exact square_segments_1 w x y hvw hxy hne
  · exact square_segments_2 w x y hvw hxy hne
  · exact square_segments_3 w x y hvw hxy hne

/-- The straight-line drawing of `pathAndPoint` used below. -/
private def pathAndPointPoint : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (8, 0)
  | 3 => (0, 4)

/-- The ordered adjacent pairs of `pathAndPoint`. -/
private theorem pathAndPoint_adj_cases {a b : Fin 4} (h : (Graph pathAndPoint).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `pathAndPointPoint`, edges at `0` meet other edges only at shared ends. -/
private theorem pathAndPoint_segments_0 (w x y : Fin 4)
    (hvw : (Graph pathAndPoint).Adj 0 w) (hxy : (Graph pathAndPoint).Adj x y)
    (hne : ({0, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (pathAndPointPoint 0) (pathAndPointPoint w) ∩
      SimpleGraph.Segment (pathAndPointPoint x) (pathAndPointPoint y) ⊆
      ({pathAndPointPoint 0, pathAndPointPoint w} : Set (ℝ × ℝ)) ∩
        {pathAndPointPoint x, pathAndPointPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases pathAndPoint_adj_cases hvw with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rcases pathAndPoint_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `pathAndPointPoint`, edges at `1` meet other edges only at shared ends. -/
private theorem pathAndPoint_segments_1 (w x y : Fin 4)
    (hvw : (Graph pathAndPoint).Adj 1 w) (hxy : (Graph pathAndPoint).Adj x y)
    (hne : ({1, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (pathAndPointPoint 1) (pathAndPointPoint w) ∩
      SimpleGraph.Segment (pathAndPointPoint x) (pathAndPointPoint y) ⊆
      ({pathAndPointPoint 1, pathAndPointPoint w} : Set (ℝ × ℝ)) ∩
        {pathAndPointPoint x, pathAndPointPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases pathAndPoint_adj_cases hvw with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases pathAndPoint_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
  · rcases pathAndPoint_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)

/-- In `pathAndPointPoint`, edges at `2` meet other edges only at shared ends. -/
private theorem pathAndPoint_segments_2 (w x y : Fin 4)
    (hvw : (Graph pathAndPoint).Adj 2 w) (hxy : (Graph pathAndPoint).Adj x y)
    (hne : ({2, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (pathAndPointPoint 2) (pathAndPointPoint w) ∩
      SimpleGraph.Segment (pathAndPointPoint x) (pathAndPointPoint y) ⊆
      ({pathAndPointPoint 2, pathAndPointPoint w} : Set (ℝ × ℝ)) ∩
        {pathAndPointPoint x, pathAndPointPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases pathAndPoint_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases pathAndPoint_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [pathAndPointPoint] at hp1 hp2 hq1 hq2
      simp only [pathAndPointPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne

/-- `pathAndPoint` is planar: in `pathAndPointPoint`, different edges meet only at shared ends. -/
private theorem pathAndPoint_planar : (Graph pathAndPoint).IsPlanar := by
  have hinj : Function.Injective pathAndPointPoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [pathAndPointPoint, Prod.ext_iff]
  refine Or.inr ⟨pathAndPointPoint, hinj, fun v w h => hinj.ne ((Graph pathAndPoint).ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact pathAndPoint_segments_0 w x y hvw hxy hne
  · exact pathAndPoint_segments_1 w x y hvw hxy hne
  · exact pathAndPoint_segments_2 w x y hvw hxy hne
  · rcases pathAndPoint_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals exact absurd h (by decide)

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

open Classical in
/-- On four vertices every degree is at most three. -/
private theorem degree_le_three (G : SimpleGraph (Fin 4)) (v : Fin 4) : G.degree v ≤ 3 := by
  have := G.degree_lt_card_verts v
  simp at this
  omega

/-- The square is well formed: bipartite by parity, planar, and of maximum degree two. -/
private theorem square_wellFormed : WellFormed square := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, isBipartite_of_parity ?_,
    square_planar, degree_le_three _⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The path with an isolated vertex is well formed. -/
private theorem pathAndPoint_wellFormed : WellFormed pathAndPoint := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, isBipartite_of_parity ?_,
    pathAndPoint_planar, degree_le_three _⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is not bipartite: two colors cannot separate three pairwise adjacent
vertices. -/
private theorem triangle_not_bipartite : ¬ (Graph triangle).IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid (show (Graph triangle).Adj 0 1 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 := c.valid (show (Graph triangle).Adj 1 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := c.valid (show (Graph triangle).Adj 0 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- `square` is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem square_feasible : HamiltonianCycleUndirectedFeasible square := by
  have h01 : (Graph square).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph square).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph square).Adj 2 3 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph square).Adj 3 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- `triangle` is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts at the isolated vertex `3` never leaves it. -/
private theorem pathAndPoint_walk_stays {u v : Fin 4} (p : (Graph pathAndPoint).Walk u v) :
    u = 3 → v = 3 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The path with an isolated vertex is not Hamiltonian: it is not connected. -/
private theorem pathAndPoint_not_feasible : ¬ HamiltonianCycleUndirectedFeasible pathAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 3 0
  exact absurd (pathAndPoint_walk_stays p rfl) (by decide)

/-- The decision problem accepts the encoding of the square. -/
example : hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode square) = true := by
  simp [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode, square_wellFormed,
    square_feasible]

/-- It rejects the encoding of a well-formed planar bipartite subcubic graph with no Hamiltonian
cycle. -/
example : WellFormed pathAndPoint ∧
    hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode pathAndPoint) = false :=
  ⟨pathAndPoint_wellFormed, by
    simp [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode,
      pathAndPoint_not_feasible]⟩

/-- It rejects the triangle, which is Hamiltonian but not bipartite: only well formedness rejects
it. -/
example : HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitPlanarBipartiteSubcubicDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := fun h => triangle_not_bipartite h.2.1
  exact ⟨triangle_feasible, by
    simp [hamiltonianCircuitPlanarBipartiteSubcubicDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has an edge listed twice. -/
example : ¬ WellFormed (4, [(0, 1), (0, 1)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitPlanarBipartiteSubcubicDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitPlanarBipartiteSubcubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarBipartiteSubcubic
