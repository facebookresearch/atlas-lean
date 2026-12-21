/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FermatTorricelliPoint

/-!
# Tests for the Fermat–Torricelli characterization

The threshold is inclusive. In the other case a point on all three constructed lines
is the unique global minimizer, not merely a point in the triangle.
-/

open MathlibExt.Geometry.FermatTorricelliPointWanted
open scoped Affine EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
  (hdim : Module.finrank ℝ V = 2) (A B C : P) (hABC : AffineIndependent ℝ ![A, B, C])

example (h : ∠ B A C = 2 * Real.pi / 3) (X : P) (hX : X ≠ A) :
    (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).vertexDistanceSum A <
      (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).vertexDistanceSum X :=
  (fermatTorricelliPoint_wanted hdim A B C hABC).2.1 0 h.ge X hX

example (h : ∀ i : Fin 3, ∠ (![A, B, C] (i + 1)) (![A, B, C] i) (![A, B, C] (i + 2)) <
    2 * Real.pi / 3) : ∃ apex : Fin 3 → P, ∀ X : P,
    (∀ i, X ∈ line[ℝ, ![A, B, C] i, apex i]) ↔
      IsMinOn (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).vertexDistanceSum Set.univ X := by
  obtain ⟨F, hF, hu, _, _, apex, _, hlines⟩ := (fermatTorricelliPoint_wanted hdim A B C hABC).1 h
  exact ⟨apex, fun X ↦ (hlines X).trans ⟨fun he ↦ he ▸ hF, hu X⟩⟩
