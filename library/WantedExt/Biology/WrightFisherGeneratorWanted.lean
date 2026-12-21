/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

@[expose] public section

set_option autoImplicit false

open Convexity ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.WrightFisherGeneratorWanted

abbrev C2SimplexFunction (K : ℕ) :=
  {g : StdSimplex ℝ (Fin K) → ℝ //
    ∃ f : (Fin K → ℝ) → ℝ, ContDiff ℝ 2 f ∧ g = fun x => f x.weights}

noncomputable def wrightFisherDrift (K : ℕ) (Q : Matrix (Fin K) (Fin K) ℝ)
    (σ : Fin K → ℝ) (x : StdSimplex ℝ (Fin K)) (i : Fin K) : ℝ :=
  (∑ j, x.weights j * Q j i) +
    x.weights i * (σ i - ∑ j, σ j * x.weights j)

/-- **Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection.**
For `K ≥ 2`, a real rate matrix `Q`, and real genic selection coefficients `σ`, the generator
is an operator on restrictions of ambient `C²` functions to
`Δ_{K-1} = {x ∈ [0, 1]^K : ∑ i, x_i = 1}`, represented by `StdSimplex ℝ (Fin K)`.
The entry `Q i j` for `i ≠ j` is the scaled mutation rate from type `i` to type `j`;
`IsRateMatrix Q` requires nonnegative off-diagonal entries and zero row sums.

Its defining condition, for every ambient `C²` function `f` and every `x ∈ Δ_{K-1}`, is
`L(f|Δ)(x) = (1/2) ∑ i,j, x_i (δ_ij - x_j) ∂_i∂_j f(x) + ∑ i, b_i(x) ∂_i f(x)`,
where `b_i(x) = ∑ j, x_j Q j i + x_i (σ_i - ∑ j, σ_j x_j)` and `δ_ij` is `1` if `i = j`
and `0` otherwise. Partial derivatives of a restriction are evaluated using its ambient
extension: `∂_i f(x) = fderiv ℝ f x (Pi.single i 1)` and
`∂_i∂_j f(x) = fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)`.
The operator's domain consists of functions admitting such an extension; the defining
condition is required for every extension of each restriction.

Sources: R. Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Springer (2008), §8.1, pp. 313–315; proof of Theorem 8.5, p. 321; Examples 7.4–7.5,
pp. 252–254, https://doi.org/10.1007/978-0-387-78168-6.
A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion
model with selection", *Annals of Applied Probability* 10 (2000), 123–162, §1, (1.1)–(1.2)
and the subsequent domain and derivative convention,
https://doi.org/10.1214/aoap/1019737667. -/
public def_wanted wrightFisherGenerator (K : ℕ) (hK : 2 ≤ K)
    (Q : Matrix (Fin K) (Fin K) ℝ) (hQ : IsRateMatrix Q) (σ : Fin K → ℝ) :
    {L : C2SimplexFunction K → StdSimplex ℝ (Fin K) → ℝ //
      ∀ (f : (Fin K → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : StdSimplex ℝ (Fin K)),
        L ⟨fun y => f y.weights, ⟨f, hf, rfl⟩⟩ x =
          (1 / 2 : ℝ) *
            (∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
              fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1))
                x.weights (Pi.single i 1)) +
          ∑ i, wrightFisherDrift K Q σ x i * fderiv ℝ f x.weights (Pi.single i 1)}

end WantedExt.Biology.WrightFisherGeneratorWanted
