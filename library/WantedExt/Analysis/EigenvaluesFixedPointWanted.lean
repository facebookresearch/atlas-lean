/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.Complex.SeveralVariables.Analytic

@[expose] public section

namespace WantedExt.Analysis.EigenvaluesFixedPointWanted

/-- **Eigenvalues at a holomorphic fixed point.** Let $n \in \mathbb{N}$, let
$U \subseteq \mathbb{C}^n$ be bounded and open, let $a \in U$, and let $f : U \to U$
be holomorphic with $f(a) = a$. Every eigenvalue $\lambda$ of the complex Fréchet derivative
$Df(a)$ satisfies $|\lambda| \le 1$.

Source: Jiří Lebl, [Tasty Bits of Several Complex Variables](https://www.jirka.org/scv/scv.pdf#page=40),
v4.5 (December 9, 2026), §1.5, Exercise 1.5.6, printed p. 40; see also Theorem 1.5.1,
pp. 37–38, and Proposition 1.3.6, p. 31. -/
theorem_wanted norm_eigenvalue_fderiv_le_one
    (n : ℕ) (U : Set (Fin n → ℂ)) (a : Fin n → ℂ)
    (f : (Fin n → ℂ) → (Fin n → ℂ))
    (hU_open : IsOpen U) (hU_bounded : Bornology.IsBounded U) (ha : a ∈ U)
    (hf_holomorphic : DifferentiableOn ℂ f U) (hf_self : Set.MapsTo f U U)
    (hf_fixed : f a = a) :
    ∀ μ : Module.End.Eigenvalues (fderiv ℂ f a).toLinearMap, ‖μ.val‖ ≤ (1 : ℝ)

end WantedExt.Analysis.EigenvaluesFixedPointWanted
