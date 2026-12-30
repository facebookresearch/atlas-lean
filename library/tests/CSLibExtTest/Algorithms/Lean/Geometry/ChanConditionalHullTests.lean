/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.ChanConditionalHull
import all Batteries.Data.List.Basic
import all Cslib.Algorithms.Lean.Sort.Merge
import Mathlib.Tactic.NormNum

/-!
# Conditional hull fixtures

The first tests run the parts of the algorithm: the scan for the best candidate, the hull of a group
of two points, and the candidates of the group of the current vertex, of a group with two vertices
and of a group consisting of the current vertex alone.

`conditionalHull` runs in full, for every family of tangent searches, when the guess is the number
of points, so that there is one group. This is done for the corners `(0, 0)`, `(4, 0)`, `(0, 4)`
with the interior point `(1, 1)`, and for the four corners of a square. With the computed output,
`conditionalHull_correct` gives the hull vertices, and then the outcome of the guess `3`, which
splits both inputs into two groups: the step returns the three corners of the triangle and fails on
the square.
-/

namespace Cslib.Algorithms.Lean.Geometry

open Cslib.Algorithms.Lean TimeM

/-! ### Parts of the algorithm -/

/-- Every index offers itself, except that `7` offers nothing. -/
private def offer (i : ℕ) : TimeM ℕ (Option ℕ) := pure (if i = 7 then none else some i)

-- Two comparisons find the least of three offers.
example : (scanBest offer (· < ·) [3, 7, 1, 2]).ret = some 1 ∧
    (scanBest offer (· < ·) [3, 7, 1, 2]).time = 2 := by decide

-- Nothing is offered.
example : (scanBest offer (· < ·) [7, 7]).ret = none ∧
    (scanBest offer (· < ·) [7, 7]).time = 0 := by decide

-- Two points are sorted with one comparison and need no orientation test.
example : (groupHull [(2, 2), (0, 0)]).ret = #[(0, 0), (2, 2)] ∧
    (groupHull [(2, 2), (0, 0)]).time = 1 := by
  norm_num [groupHull, List.mergeSortM, List.mergeM, Prod.Lex.toLex_le_toLex, convexHull,
    lowerHull, upperHull, chainScan, popNonLeft]

/-- Three group hulls: a diagonal of a square, the other diagonal, and a single point. -/
private noncomputable def hulls : Fin 3 → Array (ℝ × ℝ)
  | 0 => #[(0, 0), (2, 2)]
  | 1 => #[(0, 2), (2, 0)]
  | 2 => #[(3, 5)]

/-- Vertex `i` of hull `g`. -/
private noncomputable def pos (g : Fin 3) (i : ℕ) (h : i < (hulls g).size := by simp [hulls]) :
    HullPosition hulls := ⟨g, i, h⟩

-- The group of the current vertex `(2, 2)` offers the cyclically next vertex `(0, 0)`.
example (S : TangentSearches) :
    (groupCandidate S hulls (pos 0 1) 0).ret = some (pos 0 0) := rfl

-- Seen from `(0, 0)`, the point `(0, 2)` is to the left of `(2, 0)`: one test selects `(2, 0)`.
example (S : TangentSearches) :
    (groupCandidate S hulls (pos 0 0) 1).ret = some (pos 1 1) ∧
      (groupCandidate S hulls (pos 0 0) 1).time = 1 := by
  have h : ¬direction (0, 0) (0, 2) ((2, 0) : ℝ × ℝ) ≤ 0 := by norm_num [direction, cross]
  exact ⟨congrArg (fun i => (some ⟨1, i⟩ : Option (HullPosition hulls))) (ite_eq_right h), rfl⟩

-- A group consisting of the current vertex offers nothing. To other vertices it offers its point.
example (S : TangentSearches) : (groupCandidate S hulls (pos 2 0) 2).ret = none ∧
    (groupCandidate S hulls (pos 0 0) 2).ret = some (pos 2 0) := ⟨rfl, rfl⟩

/-! ### Two inputs -/

private noncomputable abbrev triangle : List (ℝ × ℝ) := [(1, 1), (4, 0), (0, 4), (0, 0)]

private noncomputable abbrev square : List (ℝ × ℝ) := [(2, 2), (0, 0), (2, 0), (0, 2)]

private theorem conditionalHull_triangle (S : TangentSearches) :
    (conditionalHull S triangle 4).ret = some [(0, 0), (4, 0), (0, 4)] := by
  have h : ((triangle.toChunks 4).mapM groupHull).ret = [#[(0, 0), (4, 0), (0, 4)]] := by
    norm_num [triangle, List.toChunks, List.toChunks.go, groupHull, List.mergeSortM, List.mergeM,
      Prod.Lex.toLex_le_toLex, convexHull, lowerHull, upperHull, chainScan, popNonLeft, cross]
  rw [conditionalHull, ret_bind, h]
  rfl

private theorem conditionalHull_square (S : TangentSearches) :
    (conditionalHull S square 4).ret = some [(0, 0), (2, 0), (2, 2), (0, 2)] := by
  have h : ((square.toChunks 4).mapM groupHull).ret = [#[(0, 0), (2, 0), (2, 2), (0, 2)]] := by
    norm_num [square, List.toChunks, List.toChunks.go, groupHull, List.mergeSortM, List.mergeM,
      Prod.Lex.toLex_le_toLex, convexHull, lowerHull, upperHull, chainScan, popNonLeft, cross]
  rw [conditionalHull, ret_bind, h]
  rfl

-- With the guess `3` the triangle is split into two groups, and the step returns its corners.
example : ∃ (S : TangentSearches) (out : List (ℝ × ℝ)),
    (conditionalHull S triangle 3).ret = some out ∧ out.length = 3 ∧
      out.toFinset = {(0, 0), (4, 0), (0, 4)} := by
  obtain ⟨C, S, -, hS⟩ := conditionalHull_correct
  have hnd : triangle.Nodup := by norm_num [triangle]
  have hcard : triangle.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]
    rfl
  obtain ⟨hm, -⟩ := hS triangle 4 hcard (by norm_num) hnd (by
    simp only [triangle, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) c (rfl | rfl | rfl | rfl) <;>
      norm_num [direction, cross])
  obtain ⟨-, -, -, -, h₄, hfail⟩ := hm 4 (by norm_num) le_rfl
  rw [conditionalHull_triangle] at h₄ hfail
  have hh : (planarHullVertices triangle.toFinset).card ≤ 4 := not_lt.1 fun h => by
    simpa using hfail h
  obtain ⟨out, hout, hV, -, hlen, -⟩ := h₄ hh
  obtain rfl := Option.some_inj.1 hout
  obtain ⟨-, -, -, -, h₃, -⟩ := hm 3 le_rfl (by norm_num)
  obtain ⟨out, hout, hV', -, hlen', -⟩ := h₃ hlen.ge
  refine ⟨S, out, hout, hlen'.trans hlen.symm, ?_⟩
  rw [hV', ← hV]
  simp

-- The square has four hull vertices, so the guess `3` fails.
example : ∃ S : TangentSearches, (conditionalHull S square 3).ret = none := by
  obtain ⟨C, S, -, hS⟩ := conditionalHull_correct
  have hnd : square.Nodup := by norm_num [square]
  have hcard : square.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hnd]
    rfl
  obtain ⟨hm, -⟩ := hS square 4 hcard (by norm_num) hnd (by
    simp only [square, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) c (rfl | rfl | rfl | rfl) <;>
      norm_num [direction, cross])
  obtain ⟨-, -, -, -, h₄, hfail⟩ := hm 4 (by norm_num) le_rfl
  rw [conditionalHull_square] at h₄ hfail
  have hh : (planarHullVertices square.toFinset).card ≤ 4 := not_lt.1 fun h => by
    simpa using hfail h
  obtain ⟨out, hout, -, -, hlen, -⟩ := h₄ hh
  obtain rfl := Option.some_inj.1 hout
  exact ⟨S, (hm 3 le_rfl (by norm_num)).2.2.2.2.2 (hlen ▸ by simp)⟩

end Cslib.Algorithms.Lean.Geometry
