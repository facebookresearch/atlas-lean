/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FixedPoint.DisjointSimplexFaces
import MathlibExt.Topology.BrouwerFixedPoint
import Mathlib.Tactic

/-! # Disjoint faces of a triangle and the fixed point of an edge swap -/

open Convexity Finset MathlibExt.Topology.DisjointSimplexFaces
open MathlibExt.Topology.BrouwerFixedPoint (ofFun ofFun_weights)

namespace MathlibExtTest.DisjointSimplexFaces

private abbrev Triangle := StdSimplex ℝ (Fin 3)

-- The map constant at the midpoint of the first edge forces the opposite vertex, not
-- just an arbitrary point far from that midpoint.
example : ∃ x : Triangle, x.weights 0 = 0 ∧ x.weights 1 = 0 ∧ x.weights 2 = 1 := by
  let w : Fin 3 → ℝ := ![1/2, 1/2, 0]
  let m := ofFun w (by intro i; fin_cases i <;> norm_num [w]) (by norm_num [w, Fin.sum_univ_three])
  obtain ⟨⟨x, _, sep⟩, _, _⟩ := disjoint_support_boundary_error (n := 2) (fun _ => m)
    continuous_const (fun _ => ⟨2, by simp [m, w]⟩)
  have z₀ := (sep 0).resolve_right (by norm_num [m, w])
  have z₁ := (sep 1).resolve_right (by norm_num [m, w])
  have total := x.total_of_fintype
  change (∑ i : Fin 3, x.weights i) = 1 at total
  rw [Fin.sum_univ_three, z₀, z₁] at total
  exact ⟨x, z₀, z₁, by linarith⟩

-- Compose the two directions of the exercise, then identify the fixed point of the flip.
example : ∃ x : StdSimplex ℝ (Fin 2), StdSimplex.map (Equiv.swap 0 1) x = x ∧
    x.weights 0 = 1/2 ∧ x.weights 1 = 1/2 := by
  let e := Equiv.swap (0 : Fin 2) 1
  obtain ⟨x, hx⟩ := fixed_point_of_boundary_obstruction (n := 1) (by
    rintro ⟨g, hg, into, ret⟩; exact (disjoint_support_boundary_error g hg into).2.2 ret)
    (StdSimplex.map e) (StdSimplex.continuous_map ℝ e)
  have h := congrArg (fun z : StdSimplex ℝ (Fin 2) => z.weights 0) hx
  change (StdSimplex.map e x).weights 0 = x.weights 0 at h
  rw [StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply] at h
  have equal : x.weights 1 = x.weights 0 := by simpa [e] using h
  have total := x.total_of_fintype
  change (∑ i : Fin 2, x.weights i) = 1 at total
  rw [Fin.sum_univ_two] at total
  exact ⟨x, hx, by linarith, by linarith⟩

-- The simplex of dimension zero is nonempty but has no zero-weight face.
example (g : StdSimplex ℝ (Fin 1) → StdSimplex ℝ (Fin 1)) :
    ¬ (∀ x, ∃ i, (g x).weights i = 0) := by
  intro into
  let y : StdSimplex ℝ (Fin 1) := StdSimplex.single 0
  obtain ⟨i, hi⟩ := into y
  have total := (g y).total_of_fintype
  have h₀ : (g y).weights 0 = 1 := by
    simpa only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] using total
  rw [Subsingleton.elim i 0, h₀] at hi
  exact one_ne_zero hi

end MathlibExtTest.DisjointSimplexFaces
