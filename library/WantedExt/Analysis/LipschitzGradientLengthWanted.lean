/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Gradient length from centered oscillations
-/

public section

namespace WantedExt.Analysis.LipschitzGradientLength

open Filter MeasureTheory Metric Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped NNReal Topology

/-- **Gradient length from centered oscillations.** Let $n$ be a natural number and let
$u : \mathbb R^n \to \mathbb R$ be Lipschitz with a constant $L \ge 0$:
$|u(y) - u(x)| \le L \, \|y - x\|$ for all $x, y$, with the Euclidean norm. Then for
Lebesgue-almost every $x \in \mathbb R^n$ there is a vector $g \in \mathbb R^n$, the gradient of
$u$ at $x$, such that $u$ has the Fréchet derivative $h \mapsto \langle g, h \rangle$ at $x$,
where $\langle \cdot, \cdot \rangle$ is the Euclidean inner product, such that
$\|g\| \le L$, and such that
$$\|g\| = \lim_{r \downarrow 0} \, \sup_{y \in B(x, r)} \frac{|u(y) - u(x)|}{r},$$
where $B(x, r) = \{y : \|y - x\| < r\}$ is the open ball.

Source: [J. Kinnunen, *Sobolev Spaces* (§3.4, Lemma 3.34, (3.35), pp. 81–82, Corollary 3.32,
p. 81, and Remark 3.38, p. 82; §3.3, Definition 3.26, p. 78)][kinnunen2026sobolev]. -/
theorem_wanted ae_exists_hasFDerivAt_tendsto_oscillation {n : ℕ} {L : ℝ≥0} {u : E n → ℝ}
    (hu : LipschitzWith L u) :
    ∀ᵐ x ∂volume, ∃ g : E n, HasFDerivAt u (innerSL ℝ g) x ∧ ‖g‖ ≤ L ∧
      Tendsto (fun r : ℝ => sSup ((fun y => |u y - u x| / r) '' ball x r)) (𝓝[>] 0) (𝓝 ‖g‖)

end WantedExt.Analysis.LipschitzGradientLength
