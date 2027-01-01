/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannDensity

/-!
# Smooth approximation of Neumann data on a ball

The restrictions approximate both the value and the first weak partials appearing in
the Neumann identity.
-/

open MeasureTheory Filter Topology Metric Set
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

local notation "Ω" => ball (0 : E 3) 1

example {u : E 3 → ℝ} (hu : MemNeumannH2 Ω u) :
    ∃ (G : Fin 3 → E 3 → ℝ) (φ : ℕ → E 3 → ℝ),
      (∀ i, IsWeakPartialDerivOn Ω i u (G i)) ∧
      (∀ k, IsTestFunctionOn univ (φ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - G i) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
  obtain ⟨hv, G, _, hg, _⟩ := hu
  obtain ⟨φ, hφ⟩ := isSmoothBoundedDomain_ball.exists_smooth_approximation hv hg
  exact ⟨G, φ, fun i => (hg i).2, hφ⟩
