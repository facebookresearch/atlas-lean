/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

open MeasureTheory
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

namespace WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted

-- **Centered maximal function of a ball indicator.** For $n \ge 1$ and $R > 0$, the centered
-- Hardy–Littlewood maximal function of the indicator $f = \mathbf{1}_{B(0, R)}$ of the open ball
-- of radius $R$ about the origin in Euclidean $\mathbb{R}^n$ is
-- $$Mf(x) = \sup_{r > 0} \frac{|B(x, r) \cap B(0, R)|}{|B(x, r)|},$$
-- where $B(x, r)$ is the open ball and $|A|$ is Lebesgue volume.
private noncomputable def centeredMaximalBallIndicator (n : ℕ) (R : ℝ) (x : Rn n) : ℝ :=
  sSup {a : ℝ | ∃ r : ℝ, 0 < r ∧
    volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
      volume.real (Metric.ball x r) = a}

/-- **Boundary gap for centered maximal averages of a ball indicator.** Let $n \ge 1$, $R > 0$,
and $f = \mathbf{1}_{B(0, R)}$ on Euclidean $\mathbb{R}^n$, with $B(x, r)$ the open ball and
$|A|$ Lebesgue volume. Its centered Hardy–Littlewood maximal function
$Mf(x) = \sup_{r > 0} |B(x, r) \cap B(0, R)| / |B(x, r)|$ equals $1$ at every
$x \in B(0, R)$. At every $x$ on the sphere of radius $R$ about the origin, every radius
$r > 0$ satisfies $|B(x, r) \cap B(0, R)| / |B(x, r)| \le 1 - 2^{-n}$, hence
$Mf(x) \le 1 - 2^{-n}$ on the sphere, and $Mf$ is discontinuous at each boundary point. The
hypothesis $n \ge 1$ is the source's setting; the specification does not use it.

Source: Juha Kinnunen, *Real Analysis* (Aalto University, 2026),
[§2.1, Example 2.6, p. 36](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=39), and
[its proof of the uniform boundary gap, p. 37](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=40). -/
theorem_wanted ballIndicator_boundaryGap {n : ℕ} (_hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∀ x ∈ Metric.ball (0 : Rn n) R, centeredMaximalBallIndicator n R x = 1) ∧
    (∀ x ∈ Metric.sphere (0 : Rn n) R, ∀ r : ℝ, 0 < r →
      volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
        volume.real (Metric.ball x r) ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) ∧
    (∀ x ∈ Metric.sphere (0 : Rn n) R,
      centeredMaximalBallIndicator n R x ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) ∧
    ∀ x ∈ Metric.sphere (0 : Rn n) R, ¬ ContinuousAt (centeredMaximalBallIndicator n R) x

end WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted
