/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Percolation.TwoDimensional.Maze

/-!
# Tests for local navigation in a percolation maze
-/

open StatMech StatMech.Lattice StatMech.Percolation StatMech.Percolation.Maze

-- At distance one the logarithmic strip has just one row, including both endpoints.
example (α : ℝ) : ![1, 0] ∈ strip 1 α ∧ ![0, 1] ∉ strip 1 α := by
  simp

-- Open paths in finite components do not count towards the benchmark.
example (ω : ConfigSpace (Sym2 (Site 2))) (h : infiniteClusters 2 ω = ∅) (d : ℕ) (α : ℝ) :
    crossingLength d α ω = ⊤ := by
  by_contra hn
  obtain ⟨x, _⟩ := (crossingLength_lt_top_iff d α ω).mp (lt_top_iff_ne_top.mpr hn)
  have hx := (mem_crossingRegion.mp x.property).2
  simp [h] at hx

-- The same walker tries to enter the site immediately east of the origin in every view.
private noncomputable def east : Walker Unit where
  initial := ()
  choose := fun _ u G => by
    classical
    exact if h : G.Adj u ![1, 0] then some ((), ⟨![1, 0], h⟩) else none

example : east.run 1 (fun _ => true) 1 = some ((), ![1, 0]) := by
  have hv : (view 1 (fun _ => true) (origin 2)).Adj (origin 2) ![1, 0] := by
    rw [view_adj]
    refine ⟨?_, ?_, ?_⟩
    · simp [supNorm]
    · rw [mem_visionBall, ← Nat.cast_one (R := ℝ), Nat.cast_le, supNorm_le_iff, mem_box]
      intro i
      fin_cases i <;> simp [origin]
    · simp [IsOpenEdge, Fin.sum_univ_two, origin]
  simp [Walker.run_succ, east, hv]

example : east.run 1 (fun _ => false) 1 = none := by
  simp [Walker.run_succ, east, view_adj, IsOpenEdge]

example : east.run 0 (fun _ => true) 1 = none := by
  have hv : ![1, 0] ∉ visionBall (origin 2) 0 := by
    rw [mem_visionBall, ← Nat.cast_zero (R := ℝ), Nat.cast_le, supNorm_le_iff, mem_box]
    intro h
    simpa [origin] using h 0
  simp [Walker.run_succ, east, view_adj, hv]

#print axioms mem_mazeEvent
#print axioms mazeLaw_def
#print axioms mem_strip
#print axioms mem_crossingRegion
#print axioms crossingLength_def
#print axioms crossingRegion_of_mem_mazeEvent
#print axioms crossingLength_lt_top_iff
#print axioms mem_visionBall
#print axioms view_adj
#print axioms view_eq_of_agree
#print axioms Walker.run_zero
#print axioms Walker.run_succ
#print axioms Walker.exists_walk_of_run
