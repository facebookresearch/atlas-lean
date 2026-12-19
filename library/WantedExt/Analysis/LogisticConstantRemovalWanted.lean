/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Defs

@[expose] public section

namespace WantedExt.Analysis.LogisticConstantRemovalWanted

/-- **Logistic equation with a constant removal rate.** Let $M>0$ be the carrying
capacity without removal, $k>0$ the growth coefficient, and $h\ge0$ the constant
harvesting rate. The model consists of solution and equilibrium predicates.
A trajectory $x:\mathbb{R}\to\mathbb{R}$ is a solution exactly when it is
differentiable at every real time $t$ and
$x'(t)=kx(t)(M-x(t))-h$. For a trajectory $x$ and $s\in\mathbb{R}$,
the equilibrium predicate holds exactly when $x(t)=s$ for every real time $t$
and $ks(M-s)-h=0$.

Source: Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for
Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11,
§1.6, pp. 51–52 (autonomous equations, equilibria and logistic growth) and
p. 53 (constant harvesting and its equilibrium equation). -/
public def_wanted logisticEquationWithConstantRemoval (M k h : ℝ)
    (hM : 0 < M) (hk : 0 < k) (hh : 0 ≤ h) :
    { P : ((ℝ → ℝ) → Prop) × ((ℝ → ℝ) → ℝ → Prop) //
      (∀ x : ℝ → ℝ, P.1 x ↔ ∀ t : ℝ,
        HasFDerivAt x
          (ContinuousLinearMap.toSpanSingleton ℝ (k * x t * (M - x t) - h)) t) ∧
      (∀ (x : ℝ → ℝ) (s : ℝ), P.2 x s ↔
        (∀ t : ℝ, x t = s) ∧ k * s * (M - s) - h = 0) }

end WantedExt.Analysis.LogisticConstantRemovalWanted
