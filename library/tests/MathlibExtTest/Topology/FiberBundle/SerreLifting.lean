/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.SerreLifting
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Tests for lifting compact path families in locally trivial bundles -/

open Set Bundle ContinuousMap Topology
open scoped unitInterval Manifold

namespace MathlibExtTest.FiberBundle.SerreLifting

private abbrev Z := TotalSpace ℝ (Trivial ℝ ℝ)
private abbrev p := (π ℝ (Trivial ℝ ℝ))

-- No offered chart covers the moving track from zero to two. The fiber is also
-- nondiscrete, so this is not an application of unique lifting for a covering map.
private noncomputable def chart (b : ℝ) : Trivialization ℝ p :=
  if b ≤ 1 then (Trivial.trivialization ℝ ℝ).restrOpen (Iio (3 / 2)) isOpen_Iio
  else (Trivial.trivialization ℝ ℝ).restrOpen (Ioi (1 / 2)) isOpen_Ioi

private theorem covers (b : ℝ) : b ∈ (chart b).baseSet := by
  unfold chart; split_ifs with h
  · exact ⟨mem_univ _, by change b < 3 / 2; linarith⟩
  · exact ⟨mem_univ _, by change 1 / 2 < b; linarith⟩

example (b : ℝ) : ¬ (0 ∈ (chart b).baseSet ∧ 2 ∈ (chart b).baseSet) := by
  unfold chart; split_ifs
  · rintro ⟨_, h⟩; have := h.2; change (2 : ℝ) < 3 / 2 at this; linarith
  · rintro ⟨h, _⟩; have := h.2; change (1 : ℝ) / 2 < 0 at this; linarith

-- At x = 0 the base track is constant, so even the full point, not merely its projection,
-- is fixed; at x = 1 the lift ends over two. All starting fiber coordinates are prescribed.
example : ∃ L : C(I × I, Z), (∀ x, L (0, x) = (⟨0, 3 + (x : ℝ)⟩ : Z)) ∧
    (∀ t, L (t, 0) = (⟨0, 3⟩ : Z)) ∧ p (L (1, 1)) = 2 := by
  let H : C(I × I, ℝ) := ⟨fun z ↦ 2 * (z.1 : ℝ) * (z.2 : ℝ), by fun_prop⟩
  let g : C(I, Z) := (ContinuousMap.ofClass (Trivial.homeomorphProd ℝ ℝ).symm).comp
    ⟨fun x ↦ (0, 3 + (x : ℝ)), by fun_prop⟩
  obtain ⟨L, h₀, hL, hr⟩ := Trivialization.exists_regularLift chart covers H g (by simp [g, H, p])
  refine ⟨L, h₀, fun t ↦ ?_, ?_⟩
  · rw [hr 0 (fun s ↦ by simp [H]) t]
    change (⟨0, 3 + (0 : ℝ)⟩ : Z) = ⟨0, 3⟩
    rw [add_zero]
  · simpa [H] using hL (1, 1)

-- Test the actual bundle topology on the tangent bundle of the two-sphere, not a product
-- topology on the underlying family. Only its topological fiber bundle instance is used.
private noncomputable abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
example : (⟨π (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : S → Type),
    FiberBundle.continuous_proj _ _⟩ : C(TangentBundle (𝓡 2) S, S)).IsSerreFibration :=
  FiberBundle.isSerreFibration_proj _ _

end MathlibExtTest.FiberBundle.SerreLifting
