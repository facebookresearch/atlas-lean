/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Polynomial.Bernstein
public import MathlibExt.Dynamics.FixedPointStability

/-!
# The discrete-time binomial SIS model

In a population of constant size, per time step an individual escapes death with probability
`e^{-μ}`, an infected individual escapes recovery with probability `e^{-γ}`, and a surviving
susceptible escapes infection with probability `e^{-β I}`, where `I` is the infected fraction
(`μ, γ, β > 0`).

**Deterministic model.** The infected fraction obeys `I' = F(I)` with
`F(I) = e^{-μ} (1 - I) (1 - e^{-β I}) + e^{-μ-γ} I` on `[0, 1]`, with the growth rate
`α = β e^{-μ} + e^{-μ-γ}` at the disease-free state and the basic reproduction number
`R₀ = β e^{-μ} / (1 - e^{-μ-γ})`.

**Stochastic model.** In a population of size `N` with `i` infected, the next number of infected is
`X + Y` with `X ~ Binom(i, e^{-μ-γ})` and `Y ~ Binom(N - i, e^{-μ} (1 - e^{-β i / N}))`
independent, whose mean is `N F(i / N)`. The state `0` is absorbing; the substochastic matrix of
the transitions among the states `1, …, N` has all entries positive, as the source notes after
Proposition 3.1.

## Main definitions

* `Params`, `Params.IsValid`: the parameters `μ, γ, β` and their ranges.
* `Params.F`, `Params.α`, `Params.R₀`: the map, its growth rate at `0` and the basic reproduction
  number.
* `IsGloballyAsymptoticallyStableOn`: global asymptotic stability of a point for the iterates of a
  map on a set.
* `Params.transitionProb`, `Params.substochastic`: the transition probabilities of the stochastic
  model and its substochastic matrix on the states `1, …, N`, indexed by `Fin N`.
* `Params.IsQuasiStationary`: a positive left eigenvector of that matrix with a positive
  eigenvalue, normalized to a probability vector: a quasi-stationary distribution.

## Main results

* `Params.one_lt_α_iff`, `Params.α_le_one_iff`: `α > 1` if and only if `R₀ > 1`.

## References

* S. J. Schreiber, S. Huang, J. Jiang and H. Wang, *Extinction and quasi-stationarity for
  discrete-time, endemic SIS and SIR models*, SIAM J. Appl. Math. 81 (2021), no. 5, 2195–2217,
  <https://doi.org/10.1137/20M1339015>; open copy arXiv:2005.08312v1,
  <https://doi.org/10.48550/arXiv.2005.08312>, whose numbering is used: Theorem 2.1 (the
  deterministic map), Proposition 3.1 (almost sure extinction), the paragraph after it (the
  substochastic matrix is positive, with a dominant eigenvalue in `(0, 1)` and a positive
  normalised left eigenvector, by Darroch–Seneta), Theorem 3.2 and the text after it.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS

open Real Filter Topology Set

/-- The parameters of the model: the death rate `μ`, the recovery rate `γ` and the transmission
rate `β`. -/
structure Params where
  /-- The death rate `μ`. -/
  μ : ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The transmission rate `β`. -/
  β : ℝ

/-- The ranges of the parameters: `μ`, `γ` and `β` are positive. -/
structure Params.IsValid (p : Params) : Prop where
  /-- `μ > 0`. -/
  μ_pos : 0 < p.μ
  /-- `γ > 0`. -/
  γ_pos : 0 < p.γ
  /-- `β > 0`. -/
  β_pos : 0 < p.β

/-- The **deterministic map** of the infected fraction,
`F(I) = e^{-μ} (1 - I) (1 - e^{-β I}) + e^{-μ-γ} I`. -/
noncomputable def Params.F (p : Params) (I : ℝ) : ℝ :=
  exp (-p.μ) * (1 - I) * (1 - exp (-p.β * I)) + exp (-p.μ - p.γ) * I

/-- The growth rate `α = β e^{-μ} + e^{-μ-γ}` of the infected fraction at the disease-free
state. -/
noncomputable def Params.α (p : Params) : ℝ :=
  p.β * exp (-p.μ) + exp (-p.μ - p.γ)

/-- The **basic reproduction number** `R₀ = β e^{-μ} / (1 - e^{-μ-γ})`. -/
noncomputable def Params.R₀ (p : Params) : ℝ :=
  p.β * exp (-p.μ) / (1 - exp (-p.μ - p.γ))

/-- For parameters in their ranges, `α > 1` if and only if `R₀ > 1`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Section 2 (derived here). -/
theorem Params.one_lt_α_iff {p : Params} (hp : p.IsValid) : 1 < p.α ↔ 1 < p.R₀ := by
  have h0 : 0 < 1 - exp (-p.μ - p.γ) := by
    rw [sub_pos]
    have := Real.exp_lt_exp.2 (show -p.μ - p.γ < 0 by linarith [hp.μ_pos, hp.γ_pos])
    simpa using this
  unfold Params.α Params.R₀
  rw [lt_div_iff₀ h0]
  constructor <;> intro h <;> linarith

/-- For parameters in their ranges, `α ≤ 1` if and only if `R₀ ≤ 1`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Section 2 (derived here). -/
theorem Params.α_le_one_iff {p : Params} (hp : p.IsValid) : p.α ≤ 1 ↔ p.R₀ ≤ 1 := by
  rw [← not_lt, ← not_lt, Params.one_lt_α_iff hp]

/-- The point `x` is **globally asymptotically stable on** the set `S` for the iterates of the map
`f`: it is Lyapunov stable relative to `S` (`IsLyapunovStableOn`) and every orbit that starts in `S`
tends to `x`. -/
def IsGloballyAsymptoticallyStableOn (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : Prop :=
  MathlibExt.Dynamics.FixedPointStability.IsLyapunovStableOn f S x ∧
    ∀ y ∈ S, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x)

/-- The **transition probability** of the stochastic model with population size `N` from `i` to
`j` infected: the probability that `X + Y = j` with `X ~ Binom(i, e^{-μ-γ})` and
`Y ~ Binom(N - i, e^{-μ} (1 - e^{-β i / N}))` independent. The binomial masses are Mathlib's
Bernstein polynomials, `Bin(n, s)` at `k` being `bernsteinPolynomial ℝ n k` at `s`. -/
noncomputable def Params.transitionProb (p : Params) (N i j : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (j + 1),
    (bernsteinPolynomial ℝ i x).eval (exp (-p.μ - p.γ)) *
      (bernsteinPolynomial ℝ (N - i) (j - x)).eval
        (exp (-p.μ) * (1 - exp (-p.β * ((i : ℝ) / N))))

/-- The **substochastic matrix** of the stochastic model with population size `N` on the states
`1, …, N` infected: the entry `(a, b)` is the transition probability from `a + 1` to `b + 1`. The
missing mass is the probability of extinction. -/
noncomputable def Params.substochastic (p : Params) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => p.transitionProb N ((a : ℕ) + 1) ((b : ℕ) + 1)

/-- The pair `(lam, π)` is a **quasi-stationary** pair of the stochastic model with population size
`N`: `π` is a probability vector with positive entries on the states `1, …, N`, which is a left
eigenvector of the substochastic matrix with the positive eigenvalue `lam`. -/
def Params.IsQuasiStationary (p : Params) (N : ℕ) (lam : ℝ) (π : Fin N → ℝ) : Prop :=
  0 < lam ∧ (∀ a, 0 < π a) ∧ ∑ a, π a = 1 ∧ Matrix.vecMul π (p.substochastic N) = lam • π

end Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS
