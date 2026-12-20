/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import MathlibExt.Dynamics.PoincareBendixson

@[expose] public section

namespace WantedExt.Dynamics.CrossingNullclineWanted

open Set
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

/-- **Crossing the nullcline in the right half-plane.** Let $f : \mathbb{R} \to \mathbb{R}$
be differentiable with $f(0)=0$, and let $\gamma(t)=(x(t),y(t))$ be a planar curve.
Let $I\subseteq\mathbb{R}$ be an interval. Suppose that the ordinary two-sided derivatives
satisfy $x'(t)=y(t)-f(x(t))$ and $y'(t)=-x(t)$ at every $t\in I$, and that $x(t)>0$
throughout $I$.

The hypothesis $f(0)=0$ is part of the source's system (7.26) and is not used by the conclusions.

The curve meets $y=f(x)$ at most once on $I$. At every intersection time $t_0\in I$,
the derivative of $t\mapsto y(t)-f(x(t))$ is $-x(t_0)<0$. Moreover, there is $\varepsilon>0$
such that $y(t)>f(x(t))$ for $t\in I\cap(t_0-\varepsilon,t_0)$ and
$y(t)<f(x(t))$ for $t\in I\cap(t_0,t_0+\varepsilon)$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's
preliminary version for Graduate Studies in Mathematics 140 (§7.2, (7.26), p. 216;
Lemma 7.6 and the differentiated expression for $y-f(x)$, p. 217)][teschl2012ode]. -/
theorem_wanted crossing_nullcline_right_half_plane
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (_hf0 : f 0 = 0)
    (γ : ℝ → Plane) (I : Set ℝ) (hI : I.OrdConnected)
    (hx : ∀ t ∈ I, HasDerivAt (fun s => γ s 0) (γ t 1 - f (γ t 0)) t)
    (hy : ∀ t ∈ I, HasDerivAt (fun s => γ s 1) (-γ t 0) t)
    (hpos : ∀ t ∈ I, 0 < γ t 0) :
    (∀ s ∈ I, ∀ t ∈ I,
      γ s 1 = f (γ s 0) → γ t 1 = f (γ t 0) → s = t) ∧
    ∀ t₀ ∈ I, γ t₀ 1 = f (γ t₀ 0) →
      HasDerivAt (fun t => γ t 1 - f (γ t 0)) (-γ t₀ 0) t₀ ∧
      -γ t₀ 0 < 0 ∧
      ∃ ε > 0,
        (∀ t ∈ I, t ∈ Ioo (t₀ - ε) t₀ → f (γ t 0) < γ t 1) ∧
        (∀ t ∈ I, t ∈ Ioo t₀ (t₀ + ε) → γ t 1 < f (γ t 0))

end WantedExt.Dynamics.CrossingNullclineWanted
