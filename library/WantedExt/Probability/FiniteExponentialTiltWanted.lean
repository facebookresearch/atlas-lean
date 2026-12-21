/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace WantedExt.Probability.FiniteExponentialTiltWanted

noncomputable def partitionSum {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) : ℝ :=
  ∑ x, μ x * Real.exp (∑ k, h k * ((x k : ℕ) : ℝ))

noncomputable def tiltedMass {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (x : F → Fin 2) : ℝ :=
  μ x * Real.exp (∑ k, h k * ((x k : ℕ) : ℝ)) / partitionSum μ h

noncomputable def tiltedMean {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (i : F) : ℝ :=
  ∑ x, tiltedMass μ h x * ((x i : ℕ) : ℝ)

noncomputable def tiltedCovariance {F : Type*} [Fintype F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (h : F → ℝ) (i j : F) : ℝ :=
  (∑ x, tiltedMass μ h x * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) -
    tiltedMean μ h i * tiltedMean μ h j

/-- **Covariance derivative of a finite exponential tilt.** For finite nonempty `F` and
nonnegative masses `μ` of total mass one on `F → Fin 2`, let
`Z(h) = ∑ x, μ(x) exp(∑ k, h_k x_k)` and
`μ_h(x) = μ(x) exp(∑ k, h_k x_k) / Z(h)`, interpreting binary coordinates as real numbers.
With `m_i(h) = ∑ x, μ_h(x) x_i` and
`C_ij(h) = ∑ x, μ_h(x) x_i x_j - m_i(h) m_j(h)`, the function obtained by replacing `h_j`
with `t` in `m_i` has derivative `C_ij(h)` at `t = h_j`, for every `h`, `i`, and `j`.

Source: M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and
Variational Inference*, Foundations and Trends in Machine Learning 1(1–2) (2008),
[doi:10.1561/2200000001](https://doi.org/10.1561/2200000001), §3.2, equations (3.5)–(3.7),
pp. 39–40, and Proposition 3.1, equations (3.41a)–(3.41b), p. 62, with base measure `μ`
and sufficient statistics `x ↦ x_k`. -/
theorem_wanted finiteExponentialTilt_hasDerivAt_mean
    {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    (μ : (F → Fin 2) → ℝ) (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ_sum : (∑ x, μ x) = 1)
    (h : F → ℝ) (i j : F) :
    HasDerivAt (fun t : ℝ => tiltedMean μ (Function.update h j t) i)
      (tiltedCovariance μ h i j) (h j)

end WantedExt.Probability.FiniteExponentialTiltWanted
