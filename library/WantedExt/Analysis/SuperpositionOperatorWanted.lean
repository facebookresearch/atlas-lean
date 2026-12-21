/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Pointwise superposition on real Lebesgue spaces

For $\Omega\subseteq\mathbb{R}^n$ bounded and measurable, $1\le p,q<\infty$, and
$\varphi:\mathbb{R}\to\mathbb{R}$ continuous of growth
$|\varphi(s)|\le a+b|s|^{p/q}$, the Nemytskii map
$N_\varphi:L^p(\Omega)\to L^q(\Omega)$ acts pointwise almost everywhere.
-/

public section

namespace WantedExt.Analysis.SuperpositionOperatorWanted

open MeasureTheory

/-- **Pointwise superposition operator on real Lebesgue spaces.** Let $\Omega\subseteq\mathbb{R}^n$
be bounded and Lebesgue measurable, of finite volume, let $1\le p,q<\infty$, and let
$\varphi:\mathbb{R}\to\mathbb{R}$ be continuous with $|\varphi(s)|\le a+b|s|^{p/q}$ for some $a,b>0$
and all real $s$. The superposition (Nemytskii) operator $N_\varphi:L^p(\Omega)\to L^q(\Omega)$
sends each class $u$ to the class of $x\mapsto\varphi(u(x))$: $(N_\varphi u)(x)=\varphi(u(x))$ for
almost every $x\in\Omega$.

Both $L^p(\Omega)$ and $L^q(\Omega)$ consist of real-valued functions modulo almost-everywhere
equality for the Lebesgue measure restricted to $\Omega$. The exponent $p/q$ is the quotient of the
real values of $p$ and $q$; finiteness of the volume of $\Omega$ follows from boundedness together
with measurability and is recorded as an explicit hypothesis.

Sources: John K. Hunter and Bruno Nachtergaele, _Applied Analysis_, §13.3, Example 13.13, (13.18), pp. 391–392 (not read; unverified). -/
def_wanted superpositionOperator
    (n : ℕ) (Ω : Set (Fin n → ℝ))
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : NullMeasurableSet Ω volume)
    (hΩ_vol : volume Ω < ⊤)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p < ⊤) (hq_top : q < ⊤)
    (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hgrowth : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ s : ℝ, |φ s| ≤ a + b * |s| ^ (p.toReal / q.toReal)) :
    { N : MeasureTheory.Lp ℝ p (volume.restrict Ω) →
        MeasureTheory.Lp ℝ q (volume.restrict Ω) //
      ∀ u : MeasureTheory.Lp ℝ p (volume.restrict Ω),
        ∀ᵐ x ∂(volume.restrict Ω), (N u) x = φ (u x) }

end WantedExt.Analysis.SuperpositionOperatorWanted
