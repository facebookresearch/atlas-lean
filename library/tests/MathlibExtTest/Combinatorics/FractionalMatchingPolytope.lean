/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FractionalMatchingPolytope
public import MathlibExtTest.Combinatorics.MatchingPolytope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the degree-1 fractional matching polytope

On the triangle, the degree-1 fractional matching polytope is the `degreePolytope` of the
matching polytope's tests. The triangle is not bipartite, and one half on every edge is an extreme
point of the degree-1 polytope and lies outside the matching polytope, so the two polytopes
differ. On the 4-cycle, which is bipartite, the two polytopes are equal, and one half on every
edge is the midpoint of the incidence vectors of the two perfect matchings, so it is not an
extreme point. With no edges, every degree constraint is an empty sum.
-/

@[expose] public section

open Finset MathlibExt.Combinatorics.FractionalMatchingPolytope
  MathlibExt.Combinatorics.MatchingPolytopeWanted
open MathlibExtTest.Combinatorics.MatchingPolytope (triangle half half_mem_degreePolytope
  half_not_mem_matchingPolytope degreePolytope)

namespace MathlibExtTest.Combinatorics.FractionalMatchingPolytope

/-- The incidence vector of every matching lies in the degree-1 fractional matching polytope. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : G.Subgraph} (hM : M.IsMatching) : edgeIncidence G M ∈ fractionalMatchingPolytope G :=
  matchingPolytope_subset_fractionalMatchingPolytope G (subset_convexHull ℝ _ ⟨M, hM, rfl⟩)

/-- With no edges, every degree constraint is an empty sum and the polytope is the whole space. -/
example : fractionalMatchingPolytope (⊥ : SimpleGraph (Fin 3)) = Set.univ := by
  have : IsEmpty (⊥ : SimpleGraph (Fin 3)).edgeSet := ⟨fun e => by simpa using e.2⟩
  exact Set.eq_univ_of_forall fun x => ⟨fun e => isEmptyElim e,
    fun v => (sum_eq_zero fun e _ => isEmptyElim e).trans_le zero_le_one⟩

/-! ### The triangle -/

/-- On the triangle, the degree-1 polytope is the `degreePolytope` of the matching polytope's
tests. -/
theorem fractionalMatchingPolytope_triangle :
    fractionalMatchingPolytope triangle = degreePolytope :=
  rfl

theorem half_mem : half ∈ fractionalMatchingPolytope triangle :=
  half_mem_degreePolytope

/-- The edge `s(0, 1)` of the triangle. -/
def e01 : triangle.edgeSet := ⟨s(0, 1), by decide⟩

/-- The edge `s(0, 2)` of the triangle. -/
def e02 : triangle.edgeSet := ⟨s(0, 2), by decide⟩

/-- The edge `s(1, 2)` of the triangle. -/
def e12 : triangle.edgeSet := ⟨s(1, 2), by decide⟩

theorem edge_cases (e : triangle.edgeSet) : e = e01 ∨ e = e02 ∨ e = e12 := by
  revert e; decide

/-- The three degree constraints of the triangle, written out. -/
theorem degree_le {y : triangle.edgeSet → ℝ} (hy : y ∈ fractionalMatchingPolytope triangle) :
    y e01 + y e02 ≤ 1 ∧ y e01 + y e12 ≤ 1 ∧ y e02 + y e12 ≤ 1 := by
  have h0 : univ.filter (fun e : triangle.edgeSet => (0 : Fin 3) ∈ (e : Sym2 (Fin 3))) =
      {e01, e02} := by decide
  have h1 : univ.filter (fun e : triangle.edgeSet => (1 : Fin 3) ∈ (e : Sym2 (Fin 3))) =
      {e01, e12} := by decide
  have h2 : univ.filter (fun e : triangle.edgeSet => (2 : Fin 3) ∈ (e : Sym2 (Fin 3))) =
      {e02, e12} := by decide
  have hy0 := hy.2 0
  have hy1 := hy.2 1
  have hy2 := hy.2 2
  rw [h0, sum_pair (by decide)] at hy0
  rw [h1, sum_pair (by decide)] at hy1
  rw [h2, sum_pair (by decide)] at hy2
  exact ⟨hy0, hy1, hy2⟩

/-- **One half on every edge is an extreme point of the triangle's polytope.** If it lies in the
open segment between two points of the polytope, both have total weight `3 / 2`, the most the
degree constraints allow, so all three degree constraints are tight at the first point, which
forces one half on every edge there. -/
theorem half_mem_extremePoints :
    half ∈ Set.extremePoints ℝ (fractionalMatchingPolytope triangle) := by
  refine ⟨half_mem, fun y hy z hz ⟨a, b, ha, hb, hab, hyz⟩ => ?_⟩
  obtain ⟨hy0, hy1, hy2⟩ := degree_le hy
  obtain ⟨hz0, hz1, hz2⟩ := degree_le hz
  have h (e : triangle.edgeSet) : a * y e + b * z e = 1 / 2 := by
    simpa [half] using congrFun hyz e
  have hsum : a * (3 / 2 - (y e01 + y e02 + y e12)) + b * (3 / 2 - (z e01 + z e02 + z e12)) =
      0 := by
    linear_combination (3 / 2) * hab - h e01 - h e02 - h e12
  have hY : 0 ≤ a * (3 / 2 - (y e01 + y e02 + y e12)) := mul_nonneg ha.le (by linarith)
  have hZ : 0 ≤ b * (3 / 2 - (z e01 + z e02 + z e12)) := mul_nonneg hb.le (by linarith)
  have hy3 : y e01 + y e02 + y e12 = 3 / 2 := by
    have := (mul_eq_zero.mp (by linarith : a * (3 / 2 - (y e01 + y e02 + y e12)) = 0))
    linarith [this.resolve_left ha.ne']
  funext e
  rcases edge_cases e with rfl | rfl | rfl <;> simp only [half] <;> linarith

/-- The triangle is not bipartite: it has a closed walk of length `3`. -/
theorem triangle_not_isBipartite : ¬ triangle.IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  intro h
  have := h 0 (.cons (by decide : triangle.Adj 0 1) (.cons (by decide : triangle.Adj 1 2)
    (.cons (by decide : triangle.Adj 2 0) .nil)))
  exact absurd this (by decide)

/-- **On the triangle, which is not bipartite, the two polytopes differ.** -/
theorem fractionalMatchingPolytope_triangle_ne :
    fractionalMatchingPolytope triangle ≠ matchingPolytope triangle :=
  fun h => half_not_mem_matchingPolytope (h ▸ half_mem)

/-! ### The 4-cycle -/

/-- The 4-cycle. -/
abbrev square : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

theorem square_isBipartite : square.IsBipartite :=
  SimpleGraph.Coloring.colorable (SimpleGraph.cycleGraph.bicoloring_of_even 4 (by decide))

/-- An odd set of vertices of the 4-cycle either is a single vertex, which spans no edge, or has
three vertices, whose spanned edges all meet one vertex. -/
theorem square_oddSet (U : Finset (Fin 4)) (hU : Odd U.card) :
    univ.filter (fun e : square.edgeSet => (e : Sym2 (Fin 4)) ∈ U.sym2) = ∅ ∨
      U.card = 3 ∧ ∃ t : Fin 4,
        univ.filter (fun e : square.edgeSet => (e : Sym2 (Fin 4)) ∈ U.sym2) ⊆
          univ.filter (fun e : square.edgeSet => t ∈ (e : Sym2 (Fin 4))) := by
  revert U; decide

/-- **On the 4-cycle, which is bipartite, the two polytopes are equal.** By Edmonds'
description (`matchingPolytope_eq`), it suffices that every point of the degree-1 polytope meets
the odd-set inequalities: a single vertex spans no edge, and the edges spanned by three vertices
meet one vertex, whose degree constraint bounds them by `1`. -/
theorem fractionalMatchingPolytope_square_eq :
    fractionalMatchingPolytope square = matchingPolytope square := by
  refine Set.Subset.antisymm (fun x hx => ?_) (matchingPolytope_subset_fractionalMatchingPolytope _)
  rw [matchingPolytope_eq]
  refine ⟨hx.1, hx.2, fun U hU => ?_⟩
  rcases square_oddSet U hU with hU1 | ⟨hU3, t, ht⟩
  · rw [hU1, sum_empty]
    exact Nat.cast_nonneg _
  · calc _ ≤ ∑ e ∈ univ.filter (fun e : square.edgeSet => t ∈ (e : Sym2 (Fin 4))), x e :=
          sum_le_sum_of_subset_of_nonneg ht fun e _ _ => hx.1 e
      _ ≤ 1 := hx.2 t
      _ = ((U.card / 2 : ℕ) : ℝ) := by rw [hU3]; norm_num

/-- The perfect matching `{s(0, 1), s(2, 3)}` of the 4-cycle. -/
def matchingA : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}

/-- The perfect matching `{s(1, 2), s(3, 0)}` of the 4-cycle. -/
def matchingB : Finset (Sym2 (Fin 4)) := {s(1, 2), s(3, 0)}

/-- The incidence vector of a set of edges of the 4-cycle: `1` on its edges, `0` elsewhere. -/
noncomputable def incidence (M : Finset (Sym2 (Fin 4))) : square.edgeSet → ℝ :=
  fun e => if (e : Sym2 (Fin 4)) ∈ M then 1 else 0

/-- The incidence vector of a set of edges with exactly one edge at each vertex lies in the
degree-1 polytope. -/
theorem incidence_mem {M : Finset (Sym2 (Fin 4))}
    (hM : ∀ v : Fin 4, ((univ.filter (fun e : square.edgeSet => v ∈ (e : Sym2 (Fin 4)))).filter
      (fun e : square.edgeSet => (e : Sym2 (Fin 4)) ∈ M)).card = 1) :
    incidence M ∈ fractionalMatchingPolytope square := by
  refine ⟨fun e => by unfold incidence; split_ifs <;> norm_num, fun v => ?_⟩
  simp only [incidence]
  rw [sum_boole, hM v, Nat.cast_one]

/-- One half on every edge of the 4-cycle. -/
noncomputable def halfSquare : square.edgeSet → ℝ :=
  fun _ => 1 / 2

/-- **One half on every edge of the 4-cycle is not an extreme point**: it is the midpoint of the
incidence vectors of the two perfect matchings. -/
theorem halfSquare_not_mem_extremePoints :
    halfSquare ∉ Set.extremePoints ℝ (fractionalMatchingPolytope square) := by
  intro h
  have hA := incidence_mem (M := matchingA) (by decide)
  have hB := incidence_mem (M := matchingB) (by decide)
  have hsplit : ∀ e : square.edgeSet, ((e : Sym2 (Fin 4)) ∈ matchingA ∧ (e : Sym2 (Fin 4)) ∉
      matchingB) ∨ ((e : Sym2 (Fin 4)) ∉ matchingA ∧ (e : Sym2 (Fin 4)) ∈ matchingB) := by
    decide
  have hmid : halfSquare ∈ openSegment ℝ (incidence matchingA) (incidence matchingB) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, funext fun e => ?_⟩
    rcases hsplit e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [incidence, halfSquare, h1, h2]
  have he : s(0, 1) ∈ square.edgeSet := by decide
  have := congrFun (h.2 hA hB hmid) ⟨s(0, 1), he⟩
  simp [incidence, halfSquare, matchingA] at this

end MathlibExtTest.Combinatorics.FractionalMatchingPolytope
