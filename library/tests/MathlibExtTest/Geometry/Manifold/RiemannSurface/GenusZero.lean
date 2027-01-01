/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import MathlibExt.Geometry.Manifold.Instances.RiemannSphere
import MathlibExt.Geometry.Manifold.RiemannSurface.GenusZero
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# Tests for compact Riemann surfaces of genus zero
-/

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.GenusZero

open _root_.RiemannSurface MathlibExt.Geometry.JacobianChallengeWanted.JacobianChallenge

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

-- The Riemann sphere has genus zero.
example : genus (OnePoint ℂ) = 0 :=
  genus_eq_zero_iff_homeo.mpr ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

-- Two compact Riemann surfaces of genus zero are homeomorphic.
example (h : genus X = 0) (h' : genus Y = 0) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨e⟩ := genus_eq_zero_iff_homeo.mp h
  obtain ⟨e'⟩ := genus_eq_zero_iff_homeo.mp h'
  exact ⟨e.trans e'.symm⟩

-- A compact Riemann surface of genus zero is simply connected.
example (h : genus X = 0) : SimplyConnectedSpace X := by
  obtain ⟨e⟩ := genus_eq_zero_iff_homeo.mp h
  have : SimplyConnectedSpace S² := simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  exact e.toHomotopyEquiv.simplyConnectedSpace

end MathlibExtTest.Geometry.Manifold.RiemannSurface.GenusZero
