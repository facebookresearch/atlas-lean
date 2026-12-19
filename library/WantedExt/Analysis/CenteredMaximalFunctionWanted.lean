/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
import Mathlib.Basic.ENNReal.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Centered maximal function on Euclidean space

The centered Hardy–Littlewood maximal function of a locally integrable function on $\mathbb{R}^n$.
-/

open MeasureTheory

namespace WantedExt.Analysis.CenteredMaximalFunctionWanted

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

/-- **Centered Hardy–Littlewood maximal function on Euclidean space.** Let $n \ge 1$ and let $f$
be a real locally Lebesgue-integrable function on $\mathbb{R}^n$ (its absolute value is integrable
on compact sets). Its centered Hardy–Littlewood maximal function $Mf \colon \mathbb{R}^n \to
[0,\infty]$ is the function defined by $Mf(x) = \sup_{r>0} \frac{1}{|B(x,r)|} \int_{B(x,r)}
|f(y)|\,dy$ for every $x \in \mathbb{R}^n$, where $B(x,r)$ is the open ball of radius $r$ about
$x$ and $|B(x,r)|$ is its Lebesgue measure. The conditions $n\ge1$ and local integrability of $f$
are the source's setting; the definition does not use them.

Source: Juha Kinnunen, *Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”, Definition
5.1 (Department of Mathematics, Aalto University, 2026,
https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124, printed p. 121). -/
def_wanted centeredMaximalFunction (n : ℕ) (_hn : 1 ≤ n)
    (f : Rn n → ℝ) (_hf : LocallyIntegrable f volume) :
    { M : Rn n → ENNReal // ∀ x, M x = ⨆ (r : ℝ) (_ : 0 < r),
      (∫⁻ y in Metric.ball x r, (ENNReal.ofReal ‖f y‖) ∂volume) /
        volume (Metric.ball x r) }

end WantedExt.Analysis.CenteredMaximalFunctionWanted
