/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PhyslibExt.EarthScience.WeakDiffusion

/-!
# Point evaluation and the Dirichlet energy on the unit interval

We use two copies of `EarthScience.WeakH10` for the real and imaginary parts. Point evaluation
uses their absolutely continuous representatives, whereas the energy depends only on the
almost-everywhere class of the weak derivative.
-/

namespace EarthScience.WeakH10

open MeasureTheory Set

/-- **Zero relative form bound for point evaluation.** For $0 < c < 1$, let $q_c(u) = |u(c)|^2$
on $H^1(0,1;\mathbb C)$, evaluating the absolutely continuous representative. For every
$\varepsilon > 0$ and every $u \in H^1_0(0,1;\mathbb C)$, so that $u(0) = u(1) = 0$,

$$q_c(u) \le \varepsilon E(u) + \varepsilon^{-1} \|u\|_{L^2(0,1)}^2,$$

where $E(u) = \int_0^1 |u'(x)|^2\,dx$ is the squared Lebesgue $L^2$ norm of the weak derivative.
Thus the coefficient of the energy can be arbitrarily small. Here the real and imaginary parts
of $u$ are primitives starting at $0$ of square-integrable real functions of integral zero on
$[0,1]$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate
Studies in Mathematics 157 (2014) (§6.5, point-evaluation example on p. 175, between (6.41)
on p. 174 and Theorem 6.24 on p. 175)][teschl2014mathematical] (not read; unverified). -/
public theorem_wanted norm_sq_eval_le_dirichlet_energy_add_lpNorm_sq
    {c ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (v w : WeakH10) :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let u : ℝ → ℂ := fun x => ⟨v.toFun x, w.toFun x⟩
    let du : ℝ → ℂ := fun x => ⟨v.weakDeriv x, w.weakDeriv x⟩
    let hdu : MemLp du 2 μ := memLp_re_im_iff.mp ⟨v.weakDeriv_memLp, w.weakDeriv_memLp⟩
    let u' : Lp ℂ 2 μ := hdu.toLp du
    ‖u c‖ ^ 2 ≤ ε * ‖u'‖ ^ 2 + ε⁻¹ * lpNorm u 2 μ ^ 2

end EarthScience.WeakH10
