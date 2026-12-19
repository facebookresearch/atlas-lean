/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Spherical Hausdorff measure from ball radii

The spherical Hausdorff measure on Euclidean space, defined through countable covers by open
balls with cost given by powers of the radii.
-/

@[expose] public section

namespace WantedExt.MeasureTheory.SphericalHausdorffWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
open scoped ENNReal NNReal Topology

/-- **Spherical Hausdorff measure.** For $E \subseteq \mathbb{R}^n$ and $s \ge 0$, and for
$0 < \delta \le \infty$, let $\mathcal{S}^s_\delta(E)$ be the infimum of $\sum_i r_i^s$ over all
countable covers of $E$ by open Euclidean balls $B(x_i, r_i)$ with $0 < r_i \le \delta$. The
spherical Hausdorff measure of $E$ in the radius convention is
$\mathcal{S}^s(E) = \lim_{\delta \downarrow 0} \mathcal{S}^s_\delta(E)
= \sup_{\delta > 0} \mathcal{S}^s_\delta(E)$: the ball-cover infima converge to this value as
$\delta$ tends to $0$ through positive values.

Source: Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, Definition 4.15, p. 101. -/
noncomputable def_wanted sphericalHausdorff {n : ℕ} (s : ℝ≥0) (A : Set (E n)) :
    {x : ℝ≥0∞ //
      x = sSup {y : ℝ≥0∞ | ∃ δ : ℝ, 0 < δ ∧ y = sInf
        {c : ℝ≥0∞ | ∃ C : Set ((E n) × ℝ), C.Countable ∧
          (∀ p ∈ C, 0 < p.2 ∧ p.2 ≤ δ) ∧
          A ⊆ ⋃ p ∈ C, Metric.ball p.1 p.2 ∧
          c = ∑' p : C, ENNReal.ofReal (Real.rpow p.val.2 (s : ℝ))}} ∧
      Filter.Tendsto (fun δ : ℝ => sInf
        {c : ℝ≥0∞ | ∃ C : Set ((E n) × ℝ), C.Countable ∧
          (∀ p ∈ C, 0 < p.2 ∧ p.2 ≤ δ) ∧
          A ⊆ ⋃ p ∈ C, Metric.ball p.1 p.2 ∧
          c = ∑' p : C, ENNReal.ofReal (Real.rpow p.val.2 (s : ℝ))})
        (𝓝[>] (0 : ℝ)) (𝓝 x)}

end WantedExt.MeasureTheory.SphericalHausdorffWanted
