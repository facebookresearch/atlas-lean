/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.IsolatedSingularity
public import MathlibExt.Analysis.Complex.LaurentSeries

/-! # Regular singular points of second-order linear equations -/

@[expose] public section

namespace WantedExt.Analysis.RegularSingularPointWanted

def extendsHolomorphicallyToZero (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 r) ∧
    Set.EqOn f F (Metric.ball 0 r \ {0})

/--
**Regular singular point of a second-order linear equation.** Let $r > 0$ and let
$p,q : \mathbb{C} \to \mathbb{C}$ be holomorphic on $0 < |z| < r$. Assume that they do
not both admit holomorphic extensions across $0$, so $0$ is an isolated singular point
of $y''+p(z)y'+q(z)y=0$. The regular-singular (Fuchs-type) predicate holds precisely
when $zp(z)$ and $z^2q(z)$ admit holomorphic extensions to $|z| < r$, agreeing with
the products on $0 < |z| < r$. This is the permitted-pole-order convention: at most
one for $p$ and at most two for $q$. Values assigned to $p$ and $q$ at $0$ are ignored.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS GSM 140,
author's preliminary version, §4.2, (4.20), p. 116, and (4.30), p. 117; Problem 4.17,
p. 129, for the name "of Fuchs type".
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf
-/
public def_wanted regularSingularPoint (p q : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 r \ {0}))
    (hq : DifferentiableOn ℂ q (Metric.ball 0 r \ {0}))
    (hsing : ¬ (extendsHolomorphicallyToZero p r ∧ extendsHolomorphicallyToZero q r)) :
    {regular : Prop // regular ↔
      extendsHolomorphicallyToZero (fun z : ℂ => z * p z) r ∧
      extendsHolomorphicallyToZero (fun z : ℂ => z ^ 2 * q z) r}

end WantedExt.Analysis.RegularSingularPointWanted
