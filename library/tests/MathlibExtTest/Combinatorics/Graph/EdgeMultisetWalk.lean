/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.EdgeMultisetWalk
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Edge-multiset walk checks

Concrete graphs on the nodes `Fin 4` with source `0` and sink `3`. The main example is the
edge set `E = {(0, 1), (1, 2), (2, 1), (1, 3)}`, whose edges form the single `0`-`3` trail
`0 → 1 → 2 → 1 → 3`. The negative example `{(0, 3), (1, 2), (2, 1)}` satisfies the balance
condition but carries a cycle that is not reachable from `0`.

These are elaboration and non-vacuity checks, not new results.
-/

namespace MathlibExtTest.Combinatorics.Graph.EdgeMultisetWalk

open MathlibExt.Combinatorics.Graph.EdgeMultisetWalk
open MathlibExt.Combinatorics.Graph.ArcNetwork

/-- The edge list of the trail `0 → 1 → 2 → 1 → 3`. -/
def trailList : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 1), (1, 3)]

/-- The multiset of edges of `trailList`. -/
def Wtrail : Multiset (Fin 4 × Fin 4) := (trailList : Multiset (Fin 4 × Fin 4))

/-- A balanced multiset with a cycle that `0` does not reach. -/
def Wbad : Multiset (Fin 4 × Fin 4) := ((([(0, 3), (1, 2), (2, 1)] : List (Fin 4 × Fin 4))) :
  Multiset (Fin 4 × Fin 4))

/-- An unbalanced multiset. -/
def Wunbal : Multiset (Fin 4 × Fin 4) := (([(0, 1)] : List (Fin 4 × Fin 4)) :
  Multiset (Fin 4 × Fin 4))

/-- The edges of `trailList` as a finite set. -/
def Ftrail : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 1), (1, 3)}

/-- The edges of `Wbad` as a finite set. -/
def Fbad : Finset (Fin 4 × Fin 4) := {(0, 3), (1, 2), (2, 1)}

/-- A set closed under `W`-successors contains every node reachable from its members. -/
theorem mem_of_reachableIn_of_closed {W : Multiset (Fin 4 × Fin 4)} {S : Finset (Fin 4)}
    (hS : ∀ e ∈ W, e.1 ∈ S → e.2 ∈ S) {u v : Fin 4} (hu : u ∈ S) (h : ReachableIn W u v) :
    v ∈ S := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hS _ hbc ih

/-! ## Walks, excess and balance -/

theorem trailList_walk : IsArcWalk Prod.fst Prod.snd (0 : Fin 4) 3 trailList :=
  walk_cons_mk rfl (walk_cons_mk rfl (walk_cons_mk rfl (walk_singleton rfl rfl)))

example : IsArcWalk Prod.fst Prod.snd (1 : Fin 4) 1 [(1, 2), (2, 1)] :=
  walk_cons_mk rfl (walk_singleton rfl rfl)

example : IsArcWalk Prod.fst Prod.snd (2 : Fin 4) 2 [] := walk_nil

example : excess Wtrail 0 = -1 := by decide
example : excess Wtrail 1 = 0 := by decide
example : excess Wtrail 3 = 1 := by decide
example : excess Wunbal 3 = 0 := by decide
example : excess Wunbal 1 = 1 := by decide

/-- A loop counts once on each side. -/
example : excess ((([(2, 2)] : List (Fin 4 × Fin 4))) : Multiset (Fin 4 × Fin 4)) 2 = 0 := by
  decide

theorem Wtrail_balanced : IsSTBalanced Wtrail 0 3 := by
  unfold IsSTBalanced
  decide

theorem Wbad_balanced : IsSTBalanced Wbad 0 3 := by
  unfold IsSTBalanced
  decide

example : ¬ IsSTBalanced Wunbal 0 3 := by
  unfold IsSTBalanced
  decide

/-- Balance fails with the roles of `s` and `t` swapped. -/
example : ¬ IsSTBalanced Wtrail 3 0 := by
  unfold IsSTBalanced
  decide

/-! ## Reachability and nodes -/

example : ReachableIn Wtrail 0 2 :=
  Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (by decide : ((0 : Fin 4), (1 : Fin 4)) ∈ Wtrail))
    (by decide : ((1 : Fin 4), (2 : Fin 4)) ∈ Wtrail)

example : ReachableIn Wtrail 3 3 := Relation.ReflTransGen.refl

theorem not_reachable_Wbad : ¬ ReachableIn Wbad 0 1 := fun h =>
  absurd (mem_of_reachableIn_of_closed (S := {0, 3}) (by decide) (by decide) h) (by decide)

example : IsNodeOf Wtrail 2 := ⟨(1, 2), by decide, Or.inr rfl⟩

example : ¬ IsNodeOf Wunbal 2 := by
  unfold IsNodeOf
  decide

example : (2 : Fin 4) ∈ scc Wtrail 1 :=
  ⟨Relation.ReflTransGen.single (by decide), Relation.ReflTransGen.single (by decide)⟩

example : (0 : Fin 4) ∉ scc Wtrail 1 := fun h =>
  absurd (mem_of_reachableIn_of_closed (S := {1, 2, 3}) (by decide) (by decide) h.1) (by decide)

theorem Wtrail_realizable : IsWalkRealizable (0 : Fin 4) 3 Wtrail :=
  ⟨trailList, trailList_walk, by simp [trailList], rfl⟩

example : AllReachableFrom Wtrail 0 :=
  ((isWalkRealizable_iff (by decide) Wtrail).1 Wtrail_realizable).2

theorem not_allReachable_Wbad : ¬ AllReachableFrom Wbad 0 := fun h =>
  not_reachable_Wbad (h 1 ⟨(1, 2), by decide, Or.inl rfl⟩)

/-! ## Realizability -/

theorem not_realizable_Wbad : ¬ IsWalkRealizable (0 : Fin 4) 3 Wbad := fun h =>
  not_allReachable_Wbad ((isWalkRealizable_iff (by decide) Wbad).1 h).2

example : ¬ IsWalkRealizable (0 : Fin 4) 3 Wunbal := fun h => by
  have hb := ((isWalkRealizable_iff (by decide) Wunbal).1 h).1
  revert hb
  unfold IsSTBalanced
  decide

/-- Traversing the cycle twice gives a walk that is not a trail. -/
example : IsWalkRealizable (0 : Fin 4) 3
    ((([(0, 1), (1, 2), (2, 1), (1, 2), (2, 1), (1, 3)] : List (Fin 4 × Fin 4))) :
      Multiset (Fin 4 × Fin 4)) :=
  ⟨_, walk_cons_mk rfl (walk_cons_mk rfl (walk_cons_mk rfl (walk_cons_mk rfl
    (walk_cons_mk rfl (walk_singleton rfl rfl))))), by simp, rfl⟩

theorem Ftrail_realizable : IsTrailRealizable (0 : Fin 4) 3 Ftrail :=
  ⟨trailList, trailList_walk, by simp [trailList], by decide⟩

example : HasExitEdges Ftrail.val 3 :=
  ((isTrailRealizable_iff (by decide) Ftrail (by decide)).1 Ftrail_realizable).2

theorem not_realizable_Fbad : ¬ IsTrailRealizable (0 : Fin 4) 3 Fbad := fun h =>
  not_realizable_Wbad (by unfold IsTrailRealizable at h; convert h using 1; decide)

example : ¬ HasExitEdges Fbad.val 3 := fun hx =>
  not_realizable_Fbad ((isTrailRealizable_iff (by decide) Fbad (by decide)).2
    ⟨by convert Wbad_balanced using 1; decide, hx⟩)

/-! ## The reachability constraints -/

/-- The edges of the main example. -/
def E : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 1), (1, 3)}

/-- Labels: `d 0 = 1`, `d 1 = 2`, `d 2 = d 3 = 3`. -/
def dEx : Fin 4 → ℕ := fun v => if v = 0 then 1 else if v = 1 then 2 else 3

/-- Selected in-edges `(0, 1)`, `(1, 2)` and `(1, 3)`. -/
def yEx : Fin 4 × Fin 4 → ℕ := fun e => if e = (0, 1) ∨ e = (1, 2) ∨ e = (1, 3) then 1 else 0

theorem reachILP_ex : IsReachILP E 0 3 (fun e => Wtrail.count e) dEx yEx :=
  ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- The label of the source must be `1`. -/
example : ¬ IsReachILP E 0 3 (fun e => Wtrail.count e) (fun _ => 2) yEx := fun h =>
  absurd h.d_s (by decide)

/-- Without selectors, the reachability constraints fail. -/
example : ¬ IsReachILP E 0 3 (fun e => Wtrail.count e) dEx (fun _ => 0) := fun h =>
  absurd (h.y_one 1 (by decide) (by decide)) (by decide)

/-- The edges of the negative example together with `E`. -/
def E₂ : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 1), (1, 3), (0, 3)}

example : ¬ ∃ d y, IsReachILP E₂ 0 3 (fun e => Wbad.count e) d y := by
  rw [isReachILP_feasible_iff (by decide) Wbad (by decide)]
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · exact not_allReachable_Wbad h

example : ∃ d y, IsReachILP E 0 3 (fun e => (0 : Multiset (Fin 4 × Fin 4)).count e) d y :=
  (isReachILP_feasible_iff (by decide) 0 (by decide)).2 (Or.inl rfl)

/-! ## Flow networks and decompositions -/

/-- Unit flow on every edge of `E`. -/
def N : FlowNetwork (Fin 4) where
  E := E
  s := 0
  t := 3
  noIn_iff := by decide
  noOut_iff := by decide
  f := fun e => if e ∈ E then 1 else 0
  pos := by decide
  conservation := by decide

example : N.IsWalk [(0, 1), (1, 2)] :=
  ⟨by simp, ⟨0, 2, walk_cons_mk rfl (walk_singleton rfl rfl)⟩, by decide⟩

example : ¬ N.IsWalk [(0, 2)] := fun h => absurd (h.2.2 (0, 2) (by simp)) (by decide)

/-- The single trail with weight `1`. -/
def D₁ : List (List (Fin 4 × Fin 4) × ℕ) := [(trailList, 1)]

/-- An `s`-`t` path and a cycle, each with weight `1`. -/
def D₂ : List (List (Fin 4 × Fin 4) × ℕ) := [([(0, 1), (1, 3)], 1), ([(1, 2), (2, 1)], 1)]

theorem D₁_decomposition : N.IsFlowDecomposition D₁ := by
  refine ⟨?_, by decide⟩
  simp only [D₁, List.mem_singleton]
  rintro p rfl
  exact ⟨⟨by simp [trailList], ⟨0, 3, trailList_walk⟩, by decide⟩, by decide⟩

theorem D₂_decomposition : N.IsFlowDecomposition D₂ := by
  refine ⟨?_, by decide⟩
  simp only [D₂, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl)
  · exact ⟨⟨by simp, ⟨0, 3, walk_cons_mk rfl (walk_singleton rfl rfl)⟩, by decide⟩, by decide⟩
  · exact ⟨⟨by simp, ⟨1, 1, walk_cons_mk rfl (walk_singleton rfl rfl)⟩, by decide⟩, by decide⟩

example : ¬ N.IsFlowDecomposition [([(0, 1), (1, 3)], 1)] := fun h =>
  absurd (h.2 (1, 2) (by decide)) (by decide)

example : ElementKind.walk.Admits N trailList := ⟨trailList_walk, by simp [trailList]⟩

/-- A walk that ends at `2` is not an `s`-`t` walk. -/
example : ¬ ElementKind.walk.Admits N [(0, 1), (1, 2)] := by
  rintro ⟨hw, hne⟩
  have hb := ((isWalkRealizable_iff (by decide) _).1 ⟨_, hw, hne, rfl⟩).1
  revert hb
  unfold IsSTBalanced
  decide

example : ElementKind.trail.Admits N trailList :=
  ⟨trailList_walk, by simp [trailList], by decide⟩

example : ¬ ElementKind.trail.Admits N [(0, 1), (1, 2), (2, 1), (1, 2), (2, 1), (1, 3)] :=
  fun h => absurd h.2.2 (by decide)

example : ElementKind.pathOrCycle.Admits N [(0, 1), (1, 3)] :=
  Or.inl ⟨walk_cons_mk rfl (walk_singleton rfl rfl), by simp, by decide⟩

example : ElementKind.pathOrCycle.Admits N [(1, 2), (2, 1)] :=
  Or.inr ⟨1, walk_cons_mk rfl (walk_singleton rfl rfl), by simp, by decide⟩

example : ¬ ElementKind.pathOrCycle.Admits N trailList := by
  rintro (⟨-, -, h⟩ | ⟨u, -, -, h⟩) <;> exact absurd h (by decide)

theorem hasDecomposition_walk : N.HasDecomposition .walk 1 :=
  ⟨D₁, D₁_decomposition, le_rfl, by
    simp only [D₁, List.mem_singleton]
    rintro p rfl
    exact ⟨trailList_walk, by simp [trailList]⟩⟩

example : N.HasDecomposition .trail 1 :=
  ⟨D₁, D₁_decomposition, le_rfl, by
    simp only [D₁, List.mem_singleton]
    rintro p rfl
    exact ⟨trailList_walk, by simp [trailList], by decide⟩⟩

example : N.HasDecomposition .pathOrCycle 2 :=
  ⟨D₂, D₂_decomposition, le_rfl, by
    simp only [D₂, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact Or.inl ⟨walk_cons_mk rfl (walk_singleton rfl rfl), by simp, by decide⟩
    · exact Or.inr ⟨1, walk_cons_mk rfl (walk_singleton rfl rfl), by simp, by decide⟩⟩

theorem no_empty_decomposition (D : List (List (Fin 4 × Fin 4) × ℕ))
    (hD : N.IsFlowDecomposition D) : 1 ≤ D.length := by
  rcases D with _ | ⟨p, D⟩
  · exact absurd (hD.2 (0, 1) (by decide)) (by decide)
  · simp

example (K : ElementKind) : ¬ N.HasDecomposition K 0 := by
  rintro ⟨D, hD, hlen, -⟩
  have := no_empty_decomposition D hD
  omega

example : N.IsMinimumDecomposition .walk D₁ :=
  ⟨D₁_decomposition, by
    simp only [D₁, List.mem_singleton]
    rintro p rfl
    exact ⟨trailList_walk, by simp [trailList]⟩,
    fun D' hD' _ => no_empty_decomposition D' hD'⟩

/-- One edge `0 → 1` on `Fin 2` carrying flow `2`. -/
def N₂ : FlowNetwork (Fin 2) where
  E := {(0, 1)}
  s := 0
  t := 1
  noIn_iff := by decide
  noOut_iff := by decide
  f := fun _ => 2
  pos := by decide
  conservation := by decide

/-- Two unit-weight copies of the edge are not a minimum decomposition. -/
example : ¬ N₂.IsMinimumDecomposition .walk [([(0, 1)], 1), ([(0, 1)], 1)] := by
  rintro ⟨-, -, hmin⟩
  have h := hmin [([(0, 1)], 2)]
    ⟨by
      simp only [List.mem_singleton]
      rintro p rfl
      exact ⟨⟨by simp, ⟨0, 1, walk_singleton rfl rfl⟩, by decide⟩, by decide⟩, by decide⟩
    (by
      simp only [List.mem_singleton]
      rintro p rfl
      exact ⟨walk_singleton rfl rfl, by simp⟩)
  simp at h

/-! ## The decomposition program -/

/-- The walk variables of the single trail. -/
def S₁ : List (WalkVars (Fin 4)) := [⟨fun e => Wtrail.count e, dEx, yEx, 1⟩]

example : N.IsDecompositionILP 1 true S₁ :=
  ⟨rfl, by
    simp only [S₁, List.mem_singleton]
    rintro q rfl
    exact ⟨reachILP_ex, le_rfl, fun _ => by decide⟩, by decide⟩

example (S : List (WalkVars (Fin 4))) : ¬ N.IsDecompositionILP 0 false S := by
  rintro ⟨hlen, -, hf⟩
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  exact absurd (hf (0, 1) (by decide)) (by decide)

example : ∃ S, N.IsDecompositionILP 1 false S :=
  (FlowNetwork.decompositionILP_walk_iff N 1).2 hasDecomposition_walk

example : ¬ ∃ S, N.IsDecompositionILP 0 true S := by
  rw [FlowNetwork.decompositionILP_trail_iff]
  rintro ⟨D, hD, hlen, -⟩
  have := no_empty_decomposition D hD
  omega

end MathlibExtTest.Combinatorics.Graph.EdgeMultisetWalk
