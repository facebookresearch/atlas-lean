/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Holomorphic extension from an off-center ball section

The ball of radius $2$ about $(0, 1)$ in $\mathbb{C}^2$ meets the axis $\{w = 0\}$ in the
disc of radius $\sqrt{3}$; every holomorphic function on that disc with no holomorphic
continuation across any boundary point extends to a holomorphic function on the whole ball.
-/

@[expose] public section

namespace WantedExt.Analysis.OffCenterBallSectionExtensionWanted

/-- **Holomorphic extension from an off-center ball section.** Let
$U = \{(z, w) \in \mathbb{C}^2 : |z|^2 + |w - 1|^2 < 4\}$ be the ball of radius $2$ about
$(0, 1)$ in $\mathbb{C}^2$, let $L = \{w = 0\}$ be the first coordinate axis, and let
$D = \{|z| < \sqrt{3}\}$ be the disc of radius $\sqrt{3}$ in $\mathbb{C}$. The section
$U \cap L$ is $D$ on the first coordinate. If $f$ is holomorphic on $D$ and admits no
holomorphic continuation through any point of the boundary circle $\partial D$ — for every
boundary point and every ball about it, no holomorphic function on that ball agrees with $f$
where they overlap — then there is a holomorphic function $F$ on all of $U$ with
$F(z, 0) = f(z)$ for every $z \in D$.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §4.5,
Example 4.5.2 and Figure 4.6, printed p. 146, which states the slice radius, the failure of
extension by first-coordinate projection, and the existence of an extension
(https://www.jirka.org/scv/scv.pdf#page=146). An explicit construction is posed as an
exercise in Exercise 4.5.1, p. 147; the general sufficient condition for extension is
Theorem 4.5.3, pp. 147–148. -/
theorem_wanted off_center_ball_section_extension :
    let U : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball !₂[0, 1] 2
    let L : Set (EuclideanSpace ℂ (Fin 2)) := {x | x 1 = 0}
    let D : Set ℂ := Metric.ball 0 (Real.sqrt 3)
    (U ∩ L = {x | x 1 = 0 ∧ x 0 ∈ D}) ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D →
        (∀ ζ ∈ frontier D, ∀ r : ℝ, 0 < r →
          ¬∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball ζ r) ∧
            Set.EqOn g f (D ∩ Metric.ball ζ r)) →
        ∃ F : EuclideanSpace ℂ (Fin 2) → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z ∈ D, F !₂[z, 0] = f z

end WantedExt.Analysis.OffCenterBallSectionExtensionWanted
