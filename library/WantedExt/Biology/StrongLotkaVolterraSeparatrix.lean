/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.StrongLotkaVolterraSeparatrix
public import Mathlib.Analysis.Analytic.Basic

/-!
# Global stable curve of the strong-competition saddle

The local stable-manifold construction and its global continuation are distinct from the
linearization and the backward invariance of the open rectangles. The graph is considered only
in the closed nonnegative quadrant; real analyticity is asserted on the open positive axis.
-/

@[expose] public section

open Set Filter Topology

namespace PopulationDynamics.StrongCompetition

/-- Suppose the real parameters satisfy `α,β > 1` and `δ > 0`. There exists a continuous,
strictly increasing graph over `[0,∞)`, real analytic on `(0,∞)`, through the origin and the
coexistence saddle `C=(A,B)`. Every point in the closed nonnegative quadrant has a forward
solution. For each such solution the initial state lies below the graph exactly if it tends
to `(1,0)`, above exactly if it tends to `(0,1)`, and on the graph away from the origin
exactly if it tends to `C`. The graph over `(0,A)` is the range of a single entire solution
with past limit `(0,0)` and future limit `C`. Values of the graph function for negative
arguments are immaterial. At the added origin the only regularity asserted is continuity.

Sources: Fassoni and Braga, *Resilience Analysis for Competing Populations*,
arXiv:1903.06291v3, §3, p. 14 (definition of smooth), Proposition 2 and Theorems 1(1) and 2. -/
theorem_wanted exists_separatrix {α β δ : ℝ} (hα : 1 < α) (hβ : 1 < β) (hδ : 0 < δ) :
    let C := coexistence α β
    let F := fun _ : ℝ => field α β δ
    ∃ s : ℝ → ℝ, ContinuousOn s (Ici 0) ∧ AnalyticOn ℝ s (Ioi 0) ∧
      StrictMonoOn s (Ici 0) ∧ s 0 = 0 ∧ s C.1 = C.2 ∧
      (∀ p : ℝ × ℝ, 0 ≤ p → ∃ z : ℝ → ℝ × ℝ, z 0 = p ∧ IsIntegralCurveOn z F (Ici 0)) ∧
      (∀ z : ℝ → ℝ × ℝ, 0 ≤ z 0 → IsIntegralCurveOn z F (Ici 0) →
        (Tendsto z atTop (𝓝 (1, 0)) ↔ (z 0).2 < s (z 0).1) ∧
        (Tendsto z atTop (𝓝 (0, 1)) ↔ s (z 0).1 < (z 0).2) ∧
        (Tendsto z atTop (𝓝 C) ↔ z 0 ≠ 0 ∧ (z 0).2 = s (z 0).1)) ∧
      ∃ z : ℝ → ℝ × ℝ, IsIntegralCurve z F ∧
        range z = (fun x => (x, s x)) '' Ioo 0 C.1 ∧ Tendsto z atBot (𝓝 0) ∧
        Tendsto z atTop (𝓝 C)

end PopulationDynamics.StrongCompetition
