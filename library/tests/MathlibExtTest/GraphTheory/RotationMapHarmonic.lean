/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RotationMapHarmonic
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap SimpleGraph

-- Two parallel edges join the vertices. Every step changes sides, so the walk is periodic.
private def parallel : RotationMap Bool Bool where
  rot p := (!p.1, p.2)
  rot_rot p := by simp

private theorem connected_parallel :
    (SimpleGraph.fromRel fun v w ↦ ∃ i : Bool, (parallel.rot (v, i)).1 = w).Connected := by
  constructor
  intro v w
  by_cases h : v = w
  · subst w; exact Reachable.refl _
  apply Adj.reachable
  refine ⟨h, Or.inl ⟨true, ?_⟩⟩
  cases v <;> cases w <;> simp_all [parallel]

example (f : Bool → ℝ) (hf : parallel.normalizedWalk f = f) : f false = f true := by
  obtain ⟨c, rfl⟩ := ((parallel.normalizedWalk_fixed_iff_const_and_one_simple connected_parallel).1
    f).mp hf
  rfl

-- Eigenvalue one has algebraic multiplicity one even though the graph has period two.
example : (((2 : ℝ)⁻¹ • parallel.adjMatrix).charpoly.rootMultiplicity 1) = 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    (parallel.normalizedWalk_fixed_iff_const_and_one_simple connected_parallel).2

-- Loops alone on one vertex still give a connected graph; no second eigenvalue is needed.
example (G : RotationMap Unit Bool) :
    (((2 : ℝ)⁻¹ • G.adjMatrix).charpoly.rootMultiplicity 1) = 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    (G.normalizedWalk_fixed_iff_const_and_one_simple Connected.of_subsingleton).2

-- Without connectivity, a component indicator is a nonconstant harmonic function.
example : ∃ (G : RotationMap Bool Unit) (f : Bool → ℝ),
    G.normalizedWalk f = f ∧ ¬∃ a : ℝ, f = fun _ ↦ a := by
  let G : RotationMap Bool Unit := ⟨id, fun _ ↦ rfl⟩
  let f : Bool → ℝ := fun v ↦ if v then 1 else 0
  refine ⟨G, f, funext (fun v ↦ by simp [G, normalizedWalk]), ?_⟩
  rintro ⟨a, ha⟩
  have h := (congrFun ha true).trans (congrFun ha false).symm
  norm_num [f] at h
