/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Delta domains

For real parameters $R>1$ and $0<\theta<\pi/2$, the Delta domain $D_{R,\theta}$ is the part of
the open disc of radius $R$ about $0$ outside a closed wedge with apex $1$ that points outwards
along the positive real axis. The Delta domains at a nonzero point $\xi$ are the sets
$\xi D_{R,\theta}$, and a function is Delta-analytic at $\xi$ when it is holomorphic on one of them.

## Main definitions

* `Complex.deltaDomain`: the set $D_{R,\theta}$.
* `Complex.IsDeltaDomainAt`: the Delta domains at a nonzero point.
* `Complex.IsDeltaAnalyticAt`: functions holomorphic on some Delta domain at a point.
* `Complex.IsDeltaAnalyticGermAt`: germs at $0$ with a holomorphic continuation to some Delta
  domain at a point.

## Implementation notes

Holomorphy on a set is `DifferentiableOn ℂ`, and $w\notin[1,\infty)$ means that $w$ is not a real
number $\ge1$. `Complex.deltaDomain` takes all real $R$ and $\theta$; the ranges $R>1$ and
$0<\theta<\pi/2$, and the condition $\xi\ne0$, are part of `Complex.IsDeltaDomainAt`.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VI.3, Definition VI.1,
  p. 389)][flajolet2009analytic] (not read; unverified).
-/

@[expose] public section

open Filter Topology Real

namespace Complex

/-- **Delta domains.** For real parameters $R$ and $\theta$, define

$$
D_{R,\theta}=\{w\in\mathbb C\setminus[1,\infty): |w|<R,
\ |\operatorname{Im}\operatorname{Log}(1-w)|<\pi-\theta\}.
$$

Here $\operatorname{Log}$ is the principal logarithm. The page takes $R>1$ and $0<\theta<\pi/2$;
the formula makes sense for all real $R$ and $\theta$.

Source: derived here. -/
def deltaDomain (R θ : ℝ) : Set ℂ :=
  {w | w ∉ ((↑) : ℝ → ℂ) '' Set.Ici 1 ∧ ‖w‖ < R ∧ |(log (1 - w)).im| < π - θ}

/-- **Delta domains at a point.** For $\xi\in\mathbb C\setminus\{0\}$, the Delta domains at $\xi$
are the sets $\xi D_{R,\theta}=\{\xi w:w\in D_{R,\theta}\}$ with $R>1$ and $0<\theta<\pi/2$: a set
$U$ is a Delta domain at $\xi$ when $\xi\ne 0$ and $U=\xi D_{R,\theta}$ for some such $R$ and
$\theta$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VI.3, Definition VI.1,
p. 389)][flajolet2009analytic] (not read; unverified). -/
def IsDeltaDomainAt (ξ : ℂ) (U : Set ℂ) : Prop :=
  ξ ≠ 0 ∧ ∃ R θ : ℝ, 1 < R ∧ 0 < θ ∧ θ < π / 2 ∧ U = (fun w => ξ * w) '' deltaDomain R θ

/-- **Delta-analytic functions.** A function $f\colon\mathbb C\to\mathbb C$ is Delta-analytic at
$\xi$ if it is holomorphic on some Delta domain at $\xi$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VI.3, Definition VI.1,
p. 389)][flajolet2009analytic] (not read; unverified). -/
def IsDeltaAnalyticAt (f : ℂ → ℂ) (ξ : ℂ) : Prop :=
  ∃ U, IsDeltaDomainAt ξ U ∧ DifferentiableOn ℂ f U

/-- **Delta-analytic germs.** A germ at $0$ is Delta-analytic at $\xi$ if it has a holomorphic
continuation to some Delta domain at $\xi$ that agrees with the germ: some function holomorphic on
a Delta domain at $\xi$ has the given germ at $0$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VI.3, Definition VI.1,
p. 389)][flajolet2009analytic] (not read; unverified). -/
def IsDeltaAnalyticGermAt (γ : Germ (𝓝 (0 : ℂ)) ℂ) (ξ : ℂ) : Prop :=
  ∃ U, IsDeltaDomainAt ξ U ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (g : Germ (𝓝 (0 : ℂ)) ℂ) = γ

end Complex
