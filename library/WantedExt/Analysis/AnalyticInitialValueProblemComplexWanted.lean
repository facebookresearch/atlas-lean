/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace MathlibExt.Analysis.AnalyticInitialValueProblemComplexWanted

/-- **Analytic initial-value problem in the complex domain.** Let `Ω ⊆ ℂ × ℂⁿ` be
open and connected, let `f` be analytic on `Ω`, and fix `(a, b) ∈ Ω`. The requested
set `S` consists of the solutions, each with its domain:
`S = {(U, w) | U is open and connected, a ∈ U, w is analytic on U, w(a) = b, and
∀ z ∈ U, (z, w(z)) ∈ Ω and w'(z) = f(z, w(z))}`.

The conditions on `Ω`, `f` and `(a, b)` belong to the setting of the problem. The set can be
formed without them, so the names of these four hypotheses begin with an underscore.

Here `ℂⁿ` is `Fin n → ℂ`; `f` and `w` are total functions with conditions imposed
only on `Ω` and `U`, respectively. Connectedness is expressed by `IsPreconnected`
together with membership of `(a, b)` or `a`, which ensures nonemptiness.
Analyticity of `f` is expressed by joint complex differentiability
(`DifferentiableOn ℂ f Ω`), equivalent on the open set `Ω` to separate holomorphy
in the input variables `z, w₁, …, wₙ` by Hartogs' theorem. Analyticity of `w` is
expressed by `DifferentiableOn ℂ w U`, equivalent to analyticity on the open set
`U`. The vector-valued derivative is with respect to the complex variable `z`,
using Mathlib's `HasDerivAt`, a specialization of `HasFDerivAt`.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author-hosted version, §4.1,
pp. 111–112, (4.1)–(4.3) and (4.6)
(https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf). -/
def_wanted analyticInitialValueProblem (n : ℕ)
    (Ω : Set (ℂ × (Fin n → ℂ)))
    (f : (ℂ × (Fin n → ℂ)) → (Fin n → ℂ)) (a : ℂ) (b : Fin n → ℂ)
    (_hΩ : IsOpen Ω) (_hΩc : IsPreconnected Ω)
    (_hf : DifferentiableOn ℂ f Ω) (_hmem : (a, b) ∈ Ω) :
    { S : Set (Set ℂ × (ℂ → (Fin n → ℂ))) //
      S = { p |
        IsOpen p.1 ∧
        IsPreconnected p.1 ∧
        a ∈ p.1 ∧
        DifferentiableOn ℂ p.2 p.1 ∧
        p.2 a = b ∧
        (∀ z ∈ p.1, (z, p.2 z) ∈ Ω) ∧
        ∀ z ∈ p.1, HasDerivAt p.2 (f (z, p.2 z)) z } }

end MathlibExt.Analysis.AnalyticInitialValueProblemComplexWanted
