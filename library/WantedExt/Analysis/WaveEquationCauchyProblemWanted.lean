/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Calculus.HigherPartials

@[expose] public section

namespace MathlibExt.Analysis.WaveEquationCauchyProblemWanted

open MetaMathlibExt

/-- **Classical solution of the Cauchy problem for the wave equation on the line.** For
initial displacement $f$, initial velocity $g$ and forcing $h$, a function $u(t, x)$ on
$\mathbb{R}^2$ is a classical solution exactly when it is twice continuously differentiable on
all of $\mathbb{R}^2$, satisfies $u_{tt} = u_{xx} + h$ everywhere, and has the prescribed initial
data $u(0, x) = f(x)$ and $u_t(0, x) = g(x)$ for every $x$. The first coordinate is time and the
second is position. Time ranges over all real numbers, including negative times. Taking $h = 0$
gives the homogeneous wave equation.

Source: B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of
California San Diego, June 9, 2003, §37.1, Eq. (37.12), p. 791, Eq. (37.14), p. 793,
and the proofs of Theorems 37.9 and 37.11, pp. 791–794. -/
public def_wanted IsClassicalSolution (f g : ℝ → ℝ) (h : (Fin 2 → ℝ) → ℝ) :
    {P : ((Fin 2 → ℝ) → ℝ) → Prop //
      ∀ u : (Fin 2 → ℝ) → ℝ,
        P u ↔
          ContDiffOn ℝ 2 u Set.univ ∧
            (∀ z : Fin 2 → ℝ,
              partialDeriv (partialDeriv u 0) 0 z =
                partialDeriv (partialDeriv u 1) 1 z + h z) ∧
            (∀ x : ℝ, u ![0, x] = f x) ∧
            ∀ x : ℝ, partialDeriv u 0 ![0, x] = g x}

end MathlibExt.Analysis.WaveEquationCauchyProblemWanted
