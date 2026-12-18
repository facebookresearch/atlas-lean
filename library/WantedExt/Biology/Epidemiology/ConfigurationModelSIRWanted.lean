/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Law of large numbers for the SIR epidemic on a random graph with given degrees

Janson, Luczak and Windridge (2014) study the Markovian SIR epidemic on the configuration-model
multigraph `G*` with a given degree sequence `d_1, …, d_n` (a uniformly random perfect matching
of the half-edges), and on the uniform simple graph `G` with these degrees (`G*` conditioned on
having no loops or multiple edges). Each edge from an infective to a susceptible vertex
transmits at rate `β`, and infectives recover at rate `ρ`. Revealing the matching as the
epidemic runs gives the same law of the vertex counts as fixing the graph first, which is the
form used here. With `n_{S,k}` the number of initially susceptible vertices of degree `k`, they
assume (D1)–(D6): `n_S/n → α_S > 0`, `n_I/n → α_I`, `n_R/n → α_R`; `n_{S,k}/n_S → p_k` for
every `k`, for a probability law `(p_k)` with mean `λ ∈ (0, ∞)`, and the mean degree of the
susceptibles tends to `λ`; `∑ d_i/n → μ > 0` and the total degrees of the initially susceptible,
infective and recovered vertices, divided by `n`, tend to `μ_S`, `μ_I` and `μ_R`; the largest
degree of an initial infective is `o(n)`; and `p_1 > 0` or `ρ > 0` or `μ_R > 0`. For the simple
graph they add (G1): `∑ d_i² = O(n)`. With
`v_S(θ) = α_S ∑ p_k θ^k`, `h_S(θ) = α_S ∑ k p_k θ^k`, `h_X(θ) = μ θ²`,
`h_R(θ) = μ_R θ + (μ ρ / β) θ (1 - θ)`, `h_I = h_X - h_S - h_R` and `p_I = h_I / h_X`, their
Theorems 2.6–2.7 give, when `μ_I > 0`: a unique `θ_∞ ∈ (0, 1)` with `h_I(θ_∞) = 0`; a unique
solution of `θ' = -β θ p_I(θ)`, `θ_0 = 1`, decreasing to `θ_∞`; and convergence in probability,
uniformly in time, of `S_t/n`, `I_t/n`, `R_t/n` and the number `X_{S,t}/n` of susceptible
half-edges to `v_S(θ_t)`, `Î_t`, `R̂_t = 1 - v_S(θ_t) - Î_t` and `h_S(θ_t)`, where
`Î' = β h_I h_S / h_X - ρ Î`, `Î_0 = α_I`; and `S_∞/n → v_S(θ_∞)`. Their Theorems 2.9–2.10
treat few initial infectives (`α_I = μ_I = 0`): with
`R₀ = (β / (ρ + β)) (α_S / μ) ∑ (k - 1) k p_k`, the outbreak infects `o_p(n)` vertices if
`R₀ ≤ 1`, while if `R₀ > 1` the number of susceptibles falls below `n s₀` with probability
bounded away from `0`, for every `s₀ ∈ (v_S(θ_∞), α_S)`. On the multigraph these hold without
(G1) (the remark after Theorem 2.9); when `(p_k)` has no second moment, `R₀ = ∞` and the epidemic
is supercritical (end of Section 7), so `R₀` is taken with values in `[0, ∞]`.

The statements below cover these conclusions for the vertex counts and the susceptible
half-edges; the source's convergence of the free infective and recovered half-edge counts, which
depend on the revealed matching, is not stated. The chain is the continuous-time Markov chain of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`; vertex states are coded
`0` (susceptible), `1` (infective) and `2` (recovered).

Sources: S. Janson, M. Luczak and P. Windridge, "Law of large numbers for the SIR epidemic on a
random graph with given degrees", Random Structures Algorithms 45 (2014) 726–763, conditions
(D1)–(D6) and (G1), Eqs. (2.11)–(2.24), Theorems 2.6, 2.7, 2.9 and 2.10 (arXiv:1308.5493).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ConfigurationModelSIR

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

/-! ### The theorems -/

/-- **The limit equations** (Janson, Luczak and Windridge 2014, Theorem 2.6(a)–(b)). Assume the
degree conditions (D1)–(D6) (`Conditions`, with limits `α_S, α_I, α_R`, degree law `p` of mean
`λ`, and degree-sum limits `μ, μ_S, μ_I, μ_R`), `β > 0`, `ρ ≥ 0` and `μ_I > 0`. Then (a) there
is a unique `θ_∞ ∈ (0, 1)` with `h_I(θ_∞) = 0`; moreover `h_I > 0` on `(θ_∞, 1]` and `h_I < 0`
on `(0, θ_∞)`; and (b) there is a solution `θ` of `θ' = -β θ p_I(θ)`, `θ_0 = 1` on `[0, ∞)`, any
two such solutions agree on `[0, ∞)`, and it takes values in `(θ_∞, 1]`, is antitone on
`[0, ∞)` and tends to `θ_∞`.

Source: Janson, Luczak and Windridge (2014), Theorem 2.6. -/
theorem_wanted limit_equations (d : (n : ℕ) → Fin n → ℕ) (x₀ : (n : ℕ) → Fin n → Fin 3)
    (p : ℕ → ℝ) (αS αI αR lam μ μS μI μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hμI : 0 < μI) :
    ∃ θinf : ℝ, θinf ∈ Set.Ioo 0 1 ∧ hI αS μ μR β ρ p θinf = 0 ∧
      (∀ θ ∈ Set.Ioc θinf 1, 0 < hI αS μ μR β ρ p θ) ∧
      (∀ θ ∈ Set.Ioo 0 θinf, hI αS μ μR β ρ p θ < 0) ∧
      (∀ θ' ∈ Set.Ioo (0 : ℝ) 1, hI αS μ μR β ρ p θ' = 0 → θ' = θinf) ∧
      ∃ θ : ℝ → ℝ, IsThetaSolution αS μ μR β ρ p θ ∧
        (∀ θ' : ℝ → ℝ, IsThetaSolution αS μ μR β ρ p θ' → Set.EqOn θ' θ (Set.Ici 0)) ∧
        (∀ t, 0 ≤ t → θ t ∈ Set.Ioc θinf 1) ∧ AntitoneOn θ (Set.Ici 0) ∧
        Tendsto θ atTop (𝓝 θinf)

/-- **Law of large numbers for the epidemic** (Janson, Luczak and Windridge 2014,
Theorems 2.6(c)–(d) and 2.7). Assume the degree conditions (D1)–(D6) (`Conditions`), `β > 0`,
`ρ ≥ 0` and `μ_I > 0`, and for the simple graph (`simple = true`) also (G1)
(`SquareSumBound`). Let `θ` solve `θ' = -β θ p_I(θ)`, `θ_0 = 1`, let `θ_∞ ∈ (0, 1)` be the
zero of `h_I`, and let `Î` be the solution of Eq. (2.20) (`infectiveLimit`). Then for every
`ε > 0`, the probability that for some `t ≥ 0` one of `|S_t/n - v_S(θ_t)|`, `|I_t/n - Î_t|`,
`|R_t/n - (1 - v_S(θ_t) - Î_t)|`, `|X_{S,t}/n - h_S(θ_t)|` exceeds `ε` tends to `0`, and the
probability that `|S_∞/n - v_S(θ_∞)| > ε` tends to `0`, for the epidemic on the configuration
multigraph (`simple = false`) or on the uniform simple graph (`simple = true`). (`hQ` records
that each epidemic rate matrix is a rate matrix.)

Source: Janson, Luczak and Windridge (2014), Theorems 2.6 and 2.7. -/
theorem_wanted tendsto_epidemicProb_deviation (d : (n : ℕ) → Fin n → ℕ)
    (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ) (αS αI αR lam μ μS μI μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hμI : 0 < μI) (simple : Bool) (hG1 : simple = true → SquareSumBound d)
    (hQ : ∀ n (σ : Matching (d n)), IsRateMatrix (sirRateMatrix (mult σ) β ρ))
    (θ : ℝ → ℝ) (hθ : IsThetaSolution αS μ μR β ρ p θ) (θinf : ℝ)
    (hθinf : θinf ∈ Set.Ioo 0 1) (hzero : hI αS μ μR β ρ p θinf = 0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => epidemicProb (d n) simple β ρ (hQ n) (x₀ n) fun path => ∃ t : ℝ≥0,
        ε < |(count 0 (path t) : ℝ) / n - vS αS p (θ t)| ∨
        ε < |(count 1 (path t) : ℝ) / n - infectiveLimit αS αI μ μR β ρ p θ t| ∨
        ε < |(count 2 (path t) : ℝ) / n -
          (1 - vS αS p (θ t) - infectiveLimit αS αI μ μR β ρ p θ t)| ∨
        ε < |(susceptibleHalfEdges (d n) (path t) : ℝ) / n - hS αS p (θ t)|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => epidemicProb (d n) simple β ρ (hQ n) (x₀ n) fun path =>
        ε < |(finalSusceptible path : ℝ) / n - vS αS p θinf|) atTop (𝓝 0)

/-- **Small outbreaks below threshold** (Janson, Luczak and Windridge 2014, Theorems 2.9(i)
and 2.10). Assume the degree conditions (D1)–(D6) (`Conditions`), `β > 0`, `ρ ≥ 0`,
`α_I = μ_I = 0`, that for every `n ≥ 1` some initially infective vertex has nonzero degree, and
for the simple graph (`simple = true`) also (G1) (`SquareSumBound`). If `R₀ ≤ 1` (so in
particular `(p_k)` has a finite second moment; `R₀` takes values in `[0, ∞]`), then for every
`ε > 0` the probability that more than `ε n` of the initially susceptible vertices ever get
infected (`n_S - S_∞ > ε n`) tends to `0`, on the configuration multigraph (`simple = false`) or
on the uniform simple graph (`simple = true`). (`hQ` records that each epidemic rate matrix is a
rate matrix.)

Source: Janson, Luczak and Windridge (2014), Theorems 2.9 and 2.10. -/
theorem_wanted tendsto_epidemicProb_large_of_R0_le_one (d : (n : ℕ) → Fin n → ℕ)
    (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ) (αS αR lam μ μS μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hinf : ∀ n, 0 < n → ∃ i, x₀ n i = 1 ∧ 0 < d n i)
    (simple : Bool) (hG1 : simple = true → SquareSumBound d)
    (hQ : ∀ n (σ : Matching (d n)), IsRateMatrix (sirRateMatrix (mult σ) β ρ))
    (hR0 : R0 αS μ β ρ p ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => epidemicProb (d n) simple β ρ (hQ n) (x₀ n) fun path =>
      ε * n < (count 0 (x₀ n) : ℝ) - finalSusceptible path) atTop (𝓝 0)

/-- **Large outbreaks above threshold** (Janson, Luczak and Windridge 2014, Theorems 2.9(ii)(a),
(ii)(c) and 2.10). Assume the degree conditions (D1)–(D6) (`Conditions`), `β > 0`, `ρ ≥ 0`,
`α_I = μ_I = 0`, that for every `n ≥ 1` some initially infective vertex has nonzero degree, and
for the simple graph (`simple = true`) also (G1) (`SquareSumBound`). If `R₀ > 1` in `[0, ∞]`
(including `R₀ = ∞`, when `(p_k)` has no second moment), then there is
a unique `θ_∞ ∈ (0, 1)` with `h_I(θ_∞) = 0`, `h_I > 0` on `(θ_∞, 1)` and `h_I < 0` on
`(0, θ_∞)`; and for every `s₀ ∈ (v_S(θ_∞), v_S(1))` there are `c > 0` and, for all large `n`,
probability at least `c` that the number of susceptibles falls to at most `n s₀` at some time
`t > 0` (a large outbreak), on the configuration multigraph (`simple = false`) or on the uniform
simple graph (`simple = true`). (`hQ` records that each epidemic rate matrix is a rate matrix.)

Source: Janson, Luczak and Windridge (2014), Theorems 2.9 and 2.10. -/
theorem_wanted eventually_epidemicProb_large_of_one_lt_R0 (d : (n : ℕ) → Fin n → ℕ)
    (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ) (αS αR lam μ μS μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hinf : ∀ n, 0 < n → ∃ i, x₀ n i = 1 ∧ 0 < d n i)
    (simple : Bool) (hG1 : simple = true → SquareSumBound d)
    (hQ : ∀ n (σ : Matching (d n)), IsRateMatrix (sirRateMatrix (mult σ) β ρ))
    (hR0 : 1 < R0 αS μ β ρ p) :
    ∃ θinf : ℝ, θinf ∈ Set.Ioo 0 1 ∧ hI αS μ μR β ρ p θinf = 0 ∧
      (∀ θ ∈ Set.Ioo θinf 1, 0 < hI αS μ μR β ρ p θ) ∧
      (∀ θ ∈ Set.Ioo 0 θinf, hI αS μ μR β ρ p θ < 0) ∧
      (∀ θ' ∈ Set.Ioo (0 : ℝ) 1, hI αS μ μR β ρ p θ' = 0 → θ' = θinf) ∧
      ∀ s₀ ∈ Set.Ioo (vS αS p θinf) (vS αS p 1), ∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c ≤ epidemicProb (d n) simple β ρ (hQ n) (x₀ n) fun path =>
          ∃ t : ℝ≥0, 0 < t ∧ (count 0 (path t) : ℝ) ≤ n * s₀

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
