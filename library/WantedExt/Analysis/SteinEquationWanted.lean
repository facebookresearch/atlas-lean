/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace MathlibExt.Analysis.SteinEquation

/-- **The Stein equation: series solution and uniqueness.** Let `M` and `N` be finite square
complex matrices whose eigenvalues all have modulus less than one, and let `W` be a rectangular
complex matrix of the corresponding dimensions. The series `∑ k, (Mᵀ) ^ k * W * N ^ k`
converges absolutely, and its sum is the unique solution of `X = Mᵀ * X * N + W`.

Absolute convergence means summability of the Frobenius norms of the terms. The finite index
types may be empty. The transpose `Mᵀ` is ordinary transpose, without complex conjugation.

Source: generalising B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Prentice-Hall,
1979, Section 4.2, Lemma 2.1 and the existence and uniqueness argument in the proof of
Theorem 2.1, pp. 64–65, https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF, which treat
the case `M = N = Fᵀ`, `W = Q` of a single square matrix `F` (convergence of the series, and
in Theorem 2.1 a symmetric nonnegative definite `Q`), not two matrices, a rectangular `W` or
absolute convergence. -/
public theorem_wanted stein_equation_series_solution_unique
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M : Matrix n n ℂ) (N : Matrix m m ℂ) (W : Matrix n m ℂ)
    (hM : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' M) μ → ‖μ‖ < 1)
    (hN : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' N) μ → ‖μ‖ < 1) :
    let term : ℕ → Matrix n m ℂ := fun k => (Mᵀ) ^ k * W * N ^ k
    let S : Matrix n m ℂ := ∑' k : ℕ, term k
    Summable (fun k : ℕ => ‖term k‖) ∧
      HasSum term S ∧
      S = Mᵀ * S * N + W ∧
      ∀ X : Matrix n m ℂ, X = Mᵀ * X * N + W → X = S

end MathlibExt.Analysis.SteinEquation
