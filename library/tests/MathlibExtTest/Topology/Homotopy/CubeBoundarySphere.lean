/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CubeBoundarySphere

/-!
# Tests of the marked cube-boundary quotient
-/

open Cube Metric Set Topology
open scoped unitInterval

namespace MathlibExtTest.CubeBoundarySphere

-- In dimension one both endpoints, but not the midpoint, go to the chosen point of the circle.
example (s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ q : C(I^Fin 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), IsQuotientMap q ∧
      q 0 = s ∧ q 1 = s ∧ q (fun _ ↦ ⟨1 / 2, by constructor <;> norm_num⟩) ≠ s := by
  obtain ⟨q, hq, hf, _⟩ := exists_boundaryQuotientMap_sphere (n := 1) s
  refine ⟨q, hq, (hf _).mpr ⟨0, Or.inl rfl⟩, (hf _).mpr ⟨0, Or.inr rfl⟩, fun h ↦ ?_⟩
  obtain ⟨i, hi | hi⟩ := (hf _).mp h
  all_goals apply_fun ((↑) : I → ℝ) at hi; norm_num at hi

-- In positive dimension the construction supplies all the input conditions for a sphere model
-- of the homotopy group, with no assumed quotient map or homeomorphism.
example (n : ℕ) (s : sphere (0 : EuclideanSpace ℝ (Fin ((n + 1) + 1))) 1) :
    ∃ q : C(I^Fin (n + 1), sphere (0 : EuclideanSpace ℝ (Fin ((n + 1) + 1))) 1),
      Function.Surjective q ∧ (∀ u ∈ boundary (Fin (n + 1)), q u = s) ∧
      ∀ u v, q u = q v → u = v ∨ u ∈ boundary (Fin (n + 1)) ∧ v ∈ boundary (Fin (n + 1)) := by
  obtain ⟨q, hq, hf, hk⟩ := exists_boundaryQuotientMap_sphere s
  exact ⟨q, hq.surjective, fun u ↦ (hf u).mpr, fun u v ↦ (hk u v).mp⟩

-- Opposite corners represent the same point even though the cube points are distinct.
example {n : ℕ} [NeZero n] (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ e : Quotient (boundarySetoid n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      e (Quotient.mk _ 0) = e (Quotient.mk _ 1) := by
  obtain ⟨e, he⟩ := exists_boundaryQuotientHomeomorph_sphere s
  exact ⟨e, ((he 0).mpr ⟨0, Or.inl rfl⟩).trans ((he 1).mpr ⟨0, Or.inr rfl⟩).symm⟩

end MathlibExtTest.CubeBoundarySphere
