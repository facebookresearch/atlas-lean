/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeResolvingSet
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! An unequal-arm spider, an ordinary but not strong resolving set, and boundary cases. -/

namespace SimpleGraph.TreeResolvingTests

-- A three-armed spider with two one-edge arms and one two-edge arm: 0–1, 0–2, 0–3–4.
private def spider : SimpleGraph (Fin 5) := fromRel (fun i j =>
  (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 3 ∧ j = 4))
private instance : DecidableRel spider.Adj := fun i j =>
  decidable_of_iff _ (fromRel_adj _ i j).symm

private theorem connected_spider : spider.Connected := by
  apply spider.connected_iff_exists_forall_reachable.mpr
  refine ⟨0, fun x => ?_⟩
  by_cases eq : x = 0
  · subst x; rfl
  · by_cases hx : x = 4
    · subst x
      exact (show spider.Adj 0 3 by decide).reachable.trans
        (show spider.Adj 3 4 by decide).reachable
    · exact (show spider.Adj 0 x from
        (by decide : ∀ y : Fin 5, y ≠ 0 → y ≠ 4 → spider.Adj 0 y) x eq hx).reachable

private theorem tree : spider.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected_spider, ?_⟩
  simp only [Nat.card_eq_fintype_card]; decide

example : IsLeast {k : ℕ | ∃ W : Finset (Fin 5), spider.ResolvesByDistance W ∧ W.card = k} 2 :=
  tree.subdividedStar_metricDimension 0 (by decide) (by decide)

-- Verified distance table: every edge changes the distance-to-target by at most one,
-- and a decreasing neighbor gives a walk of exactly the claimed length.
private def d : Fin 5 → Fin 5 → ℕ := ![![0,1,1,1,2], ![1,0,2,2,3], ![1,2,0,2,3],
  ![1,2,2,0,1], ![2,3,3,1,0]]
private theorem exact_dist (x y : Fin 5) : spider.dist x y = d x y := by
  have lip := (by decide : ∀ a b z, spider.Adj a b → d a z ≤ d b z + 1)
  have bound {a b : Fin 5} (p : spider.Walk a b) : d a b ≤ p.length := by
    induction p with
    | nil => exact (by decide : ∀ a : Fin 5, d a a ≤ 0) _
    | cons h q ih => exact (lip _ _ _ h).trans (Nat.add_le_add_right ih 1)
  obtain ⟨p, hp⟩ := connected_spider.exists_walk_length_eq_dist x y
  refine le_antisymm ?_ (hp ▸ bound p)
  by_cases eq : x = y
  · subst x; simp
  · obtain ⟨z, hz, down⟩ := (by decide : ∀ a b, a ≠ b → ∃ c, spider.Adj a c ∧
      d c b + 1 = d a b) x y eq
    have dec : d z y < d x y := by omega
    have ih := exact_dist z y
    have tri := connected_spider.dist_triangle (u := x) (v := z) (w := y)
    rw [spider.dist_eq_one_iff_adj.mpr hz, ih] at tri; omega
termination_by d x y

-- {1,3} resolves the tree even though 3 is not the leaf of its arm. Neither
-- landmark strongly resolves 2 and 4: neither order gives equality in the triangle bound.
private def sensors : Finset (Fin 5) := {1,3}
example : spider.ResolvesByDistance sensors ∧ ∀ w ∈ sensors,
    spider.dist w 2 < spider.dist w 4 + spider.dist 4 2 ∧
    spider.dist w 4 < spider.dist w 2 + spider.dist 2 4 := by
  constructor
  · intro x y ne; simp only [exact_dist]
    exact (by decide : ∀ a b, a ≠ b → ∃ w ∈ sensors, d a w ≠ d b w) x y ne
  · simp only [exact_dist]; decide

-- Leaving two arms empty really fails, even when the hub is itself a landmark:
-- vertices 1 and 2 have the same signature on the chosen arm and hub.
private def oneArm : Finset (Fin 5) := {0,3,4}
example : ¬ spider.ResolvesByDistance oneArm := by
  intro h
  obtain ⟨w, hw, ne⟩ := h 1 2 (by decide)
  simp only [exact_dist] at ne
  exact ne ((by decide : ∀ z ∈ oneArm, d 1 z = d 2 z) w hw)

-- A singleton landmark is necessary on K₂; with no landmark both degree-one
-- deletion tests are vacuous, but the two vertices have equal empty signatures.
example : (∀ v, Set.Subsingleton {C : ((pathGraph 2).induce {v}ᶜ).ConnectedComponent |
      ¬ (pathGraph 2).HasBranchLandmark ∅ v C}) ∧ ¬ (pathGraph 2).ResolvesByDistance ∅ := by
  constructor
  · intro v C _ D _
    induction C, D using ConnectedComponent.ind₂ with
    | h x y =>
      have eq : x = y := Subtype.ext ((by decide : ∀ v a b : Fin 2, a ≠ v → b ≠ v → a = b)
        v x y x.property y.property)
      exact congrArg _ eq
  · intro h; obtain ⟨w, hw, _⟩ := h 0 1 (by decide); exact hw

end SimpleGraph.TreeResolvingTests
