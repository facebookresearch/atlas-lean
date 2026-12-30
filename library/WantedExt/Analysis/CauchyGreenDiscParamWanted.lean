/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Parameter regularity of the Cauchy–Green integral on a fixed disc

On a fixed disc $D$ of finite positive radius, the Cauchy–Green integral
$u(p, z) = \frac{1}{\pi}\int_D g(p, \zeta)/(z - \zeta)\,dA(\zeta)$ of a density smooth near
$W \times \overline D$ is jointly smooth in $(p, z)$, and holomorphic in each parameter
coordinate in which $g$ is holomorphic with the others fixed.

## References

* Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §4.4.
-/

public section

namespace WantedExt.Analysis.CauchyGreenDiscParamWanted

open MeasureTheory Set Topology
open scoped ContDiff

/-- **Cauchy–Green integral over a disc.**
$u(p, z) = \frac{1}{\pi}\int_D \frac{g(p, \zeta)}{z - \zeta}\,dA(\zeta)$ is the Cauchy–Green
integral of the density $g$ over the open disc $D$ of radius $R$ about $c$, at the parameter $p$ and
the point $z$, where $dA$ is ordinary planar area. -/
noncomputable def cauchyGreenDiscIntegral {d : ℕ} (g : (Fin d → ℂ) → ℂ → ℂ) (c : ℂ)
    (R : ℝ) (p : Fin d → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball c R, g p ζ / (z - ζ)

/-- **Parameter regularity of the Cauchy–Green integral on a fixed disc.** Let $D \subset \mathbb C$
be the open disc of radius $R > 0$ about $c$, and let $W \subset \mathbb C^d$ be open. Let
$g(p, \zeta)$ be complex-valued and smooth (of class $C^\infty$ in real coordinates) on an open
neighbourhood $U$ of $W \times \overline D$. For $p \in W$ and $z \in D$ put
$$u(p, z) = \frac{1}{\pi}\int_D \frac{g(p, \zeta)}{z - \zeta}\,dA(\zeta),$$
where $dA$ is ordinary planar area. Then $u$ is jointly smooth (of class $C^\infty$ in real
coordinates) on $W \times D$. Moreover, for every block $s$ of parameter coordinates, if $g$
is holomorphic in each coordinate of the block with all other coordinates fixed (for $p \in W$
and $\zeta \in \overline D$), then $u$ is holomorphic in each coordinate of the block with all
other coordinates fixed (for $p \in W$ and $z \in D$).

Source: Jiří Lebl, [*Tasty Bits of Several Complex
Variables*](https://www.jirka.org/scv/scv.pdf#page=141), v4.5 (December 9, 2026), §4.4,
Lemma 4.4.6 and the paragraph immediately after it on printed p. 141 (smooth and holomorphic
parameter dependence); proof of [Lemma 4.4.7, p.
143](https://www.jirka.org/scv/scv.pdf#page=143), where the integration disc has intermediate
radius and the later variables are holomorphic parameters. -/
theorem_wanted contDiffOn_cauchyGreenDiscIntegral_param
    {d : ℕ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    {g : (Fin d → ℂ) → ℂ → ℂ}
    {U : Set ((Fin d → ℂ) × ℂ)} (hUopen : IsOpen U)
    (hUsub : W ×ˢ Metric.closedBall c R ⊆ U)
    (hg : ContDiffOn ℝ ∞ ↿g U)
    {s : Finset (Fin d)} :
    ContDiffOn ℝ ∞
      (fun q : (Fin d → ℂ) × ℂ => cauchyGreenDiscIntegral g c R q.1 q.2)
      (W ×ˢ Metric.ball c R)
    ∧ ((∀ j ∈ s, ∀ p ∈ W, ∀ ζ ∈ Metric.closedBall c R,
        DifferentiableOn ℂ (fun w : ℂ => g (Function.update p j w) ζ)
          {w : ℂ | Function.update p j w ∈ W})
      → ∀ j ∈ s, ∀ p ∈ W, ∀ z ∈ Metric.ball c R,
        DifferentiableOn ℂ
          (fun w : ℂ => cauchyGreenDiscIntegral g c R (Function.update p j w) z)
          {w : ℂ | Function.update p j w ∈ W})

end WantedExt.Analysis.CauchyGreenDiscParamWanted
