/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace WantedExt.MeasureTheory.SmallBallDerivativesWanted

/-- **Upper and lower small-ball derivatives.** Let $\mu$ and $\nu$ be positive Radon measures on
$\mathbb{R}^n$, and write $C(x, r) = \{y : |y - x| \le r\}$ for the closed ball of radius $r > 0$
about $x$. If $\mu(C(x, r)) > 0$ for every $r > 0$, the lower and upper small-ball derivatives of
$\nu$ with respect to $\mu$ at $x$ are
$\underline{D}_\mu\nu(x) = \liminf_{r \downarrow 0} \nu(C(x, r)) / \mu(C(x, r))$ and
$\overline{D}_\mu\nu(x) = \limsup_{r \downarrow 0} \nu(C(x, r)) / \mu(C(x, r))$.
If $\mu(C(x, r)) = 0$ for some $r > 0$, both derivatives are $+\infty$.
The small-ball derivative $D_\mu\nu(x)$ is defined only when the lower and upper derivatives agree
at a finite value, and is then their common value (Juha Kinnunen, *Real Analysis* (Aalto
University, 2026), §4.2, Definition 4.14, p. 97; the proof of Lemma 4.16, p. 98 specifies that the
balls are closed). -/
public def_wanted smallBallDerivatives (n : ℕ) (μ ν : Measure (E n))
    (hμ : μ.Regular) (hν : ν.Regular) (x : E n) :
    {p : ℝ≥0∞ × ℝ≥0∞ × Option ℝ≥0∞ //
      ((∀ r : ℝ, 0 < r → 0 < μ (Metric.closedBall x r)) →
        p.1 = Filter.liminf (fun r : ℝ =>
          ν (Metric.closedBall x r) / μ (Metric.closedBall x r)) (𝓝[>] 0) ∧
        p.2.1 = Filter.limsup (fun r : ℝ =>
          ν (Metric.closedBall x r) / μ (Metric.closedBall x r)) (𝓝[>] 0)) ∧
      ((∃ r : ℝ, 0 < r ∧ μ (Metric.closedBall x r) = 0) →
        p.1 = ⊤ ∧ p.2.1 = ⊤) ∧
      (∀ v : ℝ≥0∞, p.2.2 = some v ↔ (p.1 = p.2.1 ∧ p.1 = v ∧ v ≠ ⊤))}

end WantedExt.MeasureTheory.SmallBallDerivativesWanted
