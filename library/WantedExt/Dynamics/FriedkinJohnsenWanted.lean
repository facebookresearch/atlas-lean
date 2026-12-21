/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.Networks.DeGroot

/-!
# Friedkin–Johnsen stubborn-agent opinion model

The synchronous opinion trajectory of agents with susceptibilities `lam`,
row-stochastic social influence matrix `W`, and anchor (innate-opinion) vector `u`,
built on one-step DeGroot updates (`MathlibExt.Probability.Networks.degrootOpinion`).
-/

@[expose] public section

namespace WantedExt.Dynamics.FriedkinJohnsen

open scoped Matrix
open MathlibExt.Probability.Networks

/-- **Susceptibility matrix.** The diagonal matrix `Λ = diag (λ₁, …, λₙ)` built from
the per-agent susceptibilities `lam`. -/
public def susceptibilityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (lam : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal lam

/-- **Friedkin–Johnsen stubborn-agent opinion model.** The opinion trajectory
`x : ℕ → n → ℝ` of `n` agents with row-stochastic social influence matrix `W`,
susceptibilities `lam i ∈ [0, 1]`, anchor (innate-opinion) vector `u`, and initial
opinions `x₀`, updating synchronously by
`x (t + 1) = Λ *ᵥ degrootOpinion W (x t) 1 + (1 - Λ) *ᵥ u`
with `Λ = susceptibilityMatrix lam`. One DeGroot step unfolds to the social-influence
term, `degrootOpinion W y 1 = W *ᵥ y`, so this is `x (t+1) = ΛWx(t) + (I−Λ)u`.
Agents with `lam i = 0` are fully stubborn (`x (t+1) i = u i`); the sources often
take the anchor to be the initial opinions (`u = x₀`), which is the special case
`x₀ := u` of this statement.

Sources: N. E. Friedkin and E. C. Johnsen, "Social influence and opinions",
Journal of Mathematical Sociology 15 (1990), no. 3–4, 193–206, Equations (1)–(3),
DOI 10.1080/0022250X.1990.9990069; S. E. Parsegov, A. V. Proskurnikov, R. Tempo,
and N. E. Friedkin, "Novel multidimensional models of opinion dynamics in social
networks", IEEE Transactions on Automatic Control 62 (2017), no. 5, 2270–2285,
Section II, DOI 10.1109/TAC.2016.2613905. -/
public def_wanted friedkinJohnsenOpinion {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (W : Matrix n n ℝ) (hW : W ∈ Matrix.rowStochastic ℝ n)
    (lam : n → ℝ) (hlam : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1)
    (u x₀ : n → ℝ) :
    { x : ℕ → n → ℝ //
      x 0 = x₀ ∧
      ∀ t, x (t + 1) =
        susceptibilityMatrix lam *ᵥ degrootOpinion W (x t) 1 +
          (1 - susceptibilityMatrix lam) *ᵥ u }

end WantedExt.Dynamics.FriedkinJohnsen
