/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order
public import MathlibExt.Analysis.SobolevMorrey
public import WantedExt.Analysis.FriedrichsMollifierWanted

/-!
# Mass and concentration of dilated integrable kernels

For an integrable kernel on Euclidean space, every dilation has the same
integral as the kernel itself, and the mass of the dilations outside any fixed
ball about the origin vanishes as the scale tends to zero.
-/

@[expose] public section

-- Opens precede the namespace: inside `WantedExt.MeasureTheory...`, a plain
-- `open MeasureTheory` would resolve to the enclosing namespace itself.
open MeasureTheory Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.FriedrichsMollifierWanted (mollifierRescaled)

namespace WantedExt.MeasureTheory.DilatedKernelMassConcentrationWanted

/-- **Mass and concentration of dilated integrable kernels.** Let $K \in L^1(\mathbb{R}^n)$
be real-valued and, for $t > 0$, write $K_t(y) = t^{-n} K(y/t)$ for its dilation at scale
$t$. Then every scale has the same signed integral,
$\int_{\mathbb{R}^n} K_t(y)\,dy = \int_{\mathbb{R}^n} K(y)\,dy$, and for each fixed radius
$r > 0$ the absolute mass outside the open ball $B(0, r)$ vanishes in the small-scale limit:
$\lim_{t \downarrow 0} \int_{\mathbb{R}^n \setminus B(0,r)} |K_t(y)|\,dy = 0$.

Sources: Juha Kinnunen, _Real Analysis_ (Aalto University, 2026),
[§3.2, Definition 3.8, p. 63](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=66)
and [Lemma 3.11(1)–(2), p. 65](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=68). -/
public theorem_wanted dilatedKernelMassConcentration (n : ℕ) (K : E n → ℝ)
    (hK : Integrable K volume) :
    (∀ t : ℝ, 0 < t →
      ∫ y, mollifierRescaled K t y ∂volume = ∫ y, K y ∂volume) ∧
    ∀ r : ℝ, 0 < r →
      Tendsto (fun t : ℝ => ∫ y in (Metric.ball (0 : E n) r)ᶜ,
        |mollifierRescaled K t y| ∂volume) (𝓝[>] 0) (𝓝 0)

end WantedExt.MeasureTheory.DilatedKernelMassConcentrationWanted
