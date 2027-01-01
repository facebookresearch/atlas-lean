/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TrailPartition
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Explicit decompositions and boundary cases for the minimum trail count. -/

namespace SimpleGraph.TrailPartitionTests

private abbrev star := starGraph (0 : Fin 5)

private def armPair (i j : Fin 5) (hi : star.Adj i 0) (hj : star.Adj 0 j) : star.TrailPiece :=
  ⟨i, j, .cons hi (.cons hj .nil)⟩
private def a := armPair 1 2 (by decide) (by decide)
private def b := armPair 3 4 (by decide) (by decide)

-- Actual trails 1–0–2 and 3–0–4 cover the star: repeating a vertex across trails is legal.
private theorem star_witness : star.IsTrailPartition [a, b] := by
  constructor
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · refine ⟨by decide, ?_⟩
    rintro ⟨i, j⟩; exact (by decide : ∀ i j : Fin 5, star.Adj i j →
      s(i, j) ∈ [a, b].flatMap (fun p => p.walk.edges)) i j

example : IsLeast {n : ℕ | ∃ L, star.IsTrailPartition L ∧ L.length = n} 2 := by
  have h := (connected_starGraph (0 : Fin 5)).isLeast_trailPartition
    (show star.edgeSet.Nonempty from ⟨s(0, 1), by decide⟩)
  have odd : (Finset.univ.filter (fun v => Odd (star.degree v))).card = 4 := by decide
  simpa [odd] using h

example : ([a, b].flatMap (fun p => [p.start, p.stop])).Nodup :=
  (star_witness.endpoints_of_card_eq (by decide)).1

-- A triangle has no odd vertices but still needs a trail; a graph without edges needs none.
example : IsLeast {n : ℕ | ∃ L, (completeGraph (Fin 3)).IsTrailPartition L ∧ L.length = n} 1 := by
  have h := (connected_top (V := Fin 3)).isLeast_trailPartition
    (show (completeGraph (Fin 3)).edgeSet.Nonempty from ⟨s(0, 1), by decide⟩)
  have zero : (Finset.univ.filter (fun v => Odd ((completeGraph (Fin 3)).degree v))).card = 0 :=
    by decide
  rw [zero] at h
  exact h

example : IsLeast {n : ℕ | ∃ L, (⊥ : SimpleGraph (Fin 0)).IsTrailPartition L ∧ L.length = n} 0 :=
  isLeast_trailPartition_edgeless edgeSet_bot

-- Disjoint triangles give a sharp warning about connectedness: all six degrees are even,
-- but a single trail cannot traverse edges on both sides.
private def triangles : SimpleGraph (Bool × Fin 3) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩
private instance : DecidableRel triangles.Adj := fun u v =>
  inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))
private theorem same_side {x y} (p : triangles.Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

example : (∀ v, Even (triangles.degree v)) ∧
    ¬ ∃ L, triangles.IsTrailPartition L ∧ L.length = 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨L, h, hl⟩
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl
  have he := (h.isTrail (p := p) (by simp)).isEulerian_of_forall_mem
    (fun e he => by simpa using h.2.2 e he)
  have hn (v) : ¬ triangles.IsIsolated v := by
    obtain ⟨w, hw⟩ := (by decide : ∀ v, ∃ w, triangles.Adj v w) v
    exact fun hi => hi w hw
  obtain ⟨q⟩ := he.connected_of_forall_not_isIsolated hn (false, 0) (true, 0)
  exact Bool.false_ne_true (same_side q)

end SimpleGraph.TrailPartitionTests
