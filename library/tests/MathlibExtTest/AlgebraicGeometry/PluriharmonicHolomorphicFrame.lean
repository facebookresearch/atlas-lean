/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PluriharmonicHolomorphicFrame
import MathlibExt.AlgebraicGeometry.BarGaugeCoordinateStep

/-!
# Tests for local holomorphic frames
-/

open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open Filter Topology LocalBar
open scoped ContDiff Manifold BoundedContinuousFunction

/-- The local operator commutes with translation even without a support hypothesis. -/
example (f : ℂ →ᵇ ℂ) (a z : ℂ) : cauchy (shift a f) z = cauchy f (z + a) := by
  rw [cauchy_shift]
  rfl

/-- The small-coefficient result applies even at the zero coefficient. -/
example : IsUnit (value (0 : ℂ →ᵇ ℂ)) := (value_spec (R := ℂ)).self_of_nhds.2.1

/-- No positive dimension is needed to normalize the solution of a flat system. -/
example : ∃ Q : Coordinates 0 → ℂ, Q 0 = 1 ∧ ∀ᶠ y in 𝓝 0,
    ContDiffAt ℝ ∞ Q y ∧ IsUnit (Q y) ∧ ∀ v, bar Q v y = 0 := by
  simpa using local_gauge (0 : Coordinates 0) (PiLp.basisFun 2 ℂ (Fin 0))
    (fun _ => (0 : Coordinates 0 →L[ℝ] ℂ)) (fun _ _ => 0) (by simp)
    (.of_forall fun _ => ⟨fun _ => contDiffAt_const, by simp [bar]⟩)

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)

/-- The constructed gauge solves the original equation at its normalized center. -/
example (hh : IsPluriharmonic B h A) (x : M) (v : Coordinates n) :
    let F := pluriharmonic_local_holomorphic_frame B h A hh x
    F.gauge x = 1 ∧ barGaugeValue B h A F.originalFrame F.domain F.gauge ⟨x, F.contains⟩ v = 0 := by
  let F := pluriharmonic_local_holomorphic_frame B h A hh x
  exact ⟨F.initial, F.bar ⟨x, F.contains⟩ v⟩
