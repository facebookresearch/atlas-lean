/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ParticlePairing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-! # First-order limits and critical stationarity for fixed-agent pairing -/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace WantedExt.Biology.Dynamics.ParticlePairingWanted

open Domains.Biology.Dynamics.ParticlePairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Overloaded first-order limit.** The type counts `C N j` sum to `N` and their fractions tend
to positive `c j < 1` with sum one. Splitting and pairing rates are strictly positive. The agent
fraction tends to `r ∈ (0,1)`. The starts are deterministic; for all sufficiently large `N` they
have the same number `z₀` of free agents, and their free-particle fractions converge to `f₀` with
sum `1 - r`. The type and initial fraction sums are retained explicitly from the source; they also
follow by taking limits in the count sums and the fixed-free-agent identity. Then there is a
trajectory `f` starting at `f₀`, differentiable on `[0,∞)` (right derivative at zero), whose
coordinate `f j` has the derivative
`η j * (c j - f j) - pairRate j * f j * (∑ k, η k * (c k - f k)) / (∑ k, pairRate k * f k)`
(`overloadedDrift`), with coordinate bounds `0 ≤ f(t) j ≤ c j` and sum `1 - r`. On each finite
interval `[0,T]`, the outer probability that any coordinate of the chain divided by `N` differs
from the trajectory by more than `ε > 0` tends to zero. This expresses process convergence to the
continuous deterministic limit in uniform-on-bounded-interval probability. The term at `N = 0` is
immaterial.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3.1, Proposition 5 and its proof, pp. 10–11)][fromion2023pairing].
The source does not prove the limit in this form: Proposition 5 prints the drift (25) with
the opposite sign of its integral identity (23), which the drift here follows, and its proof
omits the identification of the limit (p. 11). The assumptions are (5), (16) and (18)–(20). -/
theorem_wanted overloaded_limit (C : ℕ → ι → ℕ) (A : ℕ → ℕ) (pairRate η : ι → ℝ≥0)
    (c f₀ : ι → ℝ) (r : ℝ) (z₀ : ℕ) (initial : ∀ N, State (C N) (A N))
    (htotal : ∀ N, ∑ j, C N j = N)
    (hc : ∀ j, 0 < c j ∧ c j < 1) (_hcsum : ∑ j, c j = 1)
    (hr : r ∈ Set.Ioo 0 1) (hp : ∀ j, 0 < pairRate j) (hη : ∀ j, 0 < η j)
    (hC : ∀ j, Tendsto (fun N => (C N j : ℝ) / N) atTop (𝓝 (c j)))
    (hA : Tendsto (fun N => (A N : ℝ) / N) atTop (𝓝 r))
    (hz : ∀ᶠ N in atTop, freeAgents (initial N) = z₀)
    (hinit : ∀ j, Tendsto (fun N => ((initial N).val j : ℝ) / N) atTop (𝓝 (f₀ j)))
    (_hfsum : ∑ j, f₀ j = 1 - r) :
    ∃ f : ℝ → ι → ℝ, f 0 = f₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt f (overloadedDrift c pairRate η (f t)) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, (∀ j, f t j ∈ Set.Icc 0 (c j)) ∧ ∑ j, f t j = 1 - r) ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun N =>
          (ctmcInputMeasure (isRateMatrix_generator (C := C N) (A := A N) pairRate η))
            {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∃ j,
              ε < |((ctmcPath (generator pairRate η) (initial N) ω t).val j : ℝ) / N -
                f t j|}) atTop (𝓝 0)

/-- **Overloaded equilibrium.** For positive fractions `c j` summing to one, positive
pairing and splitting rates, and an agent fraction `r ∈ (0,1)`, there is one positive
`h` with `∑ j, c j * (η j / pairRate j) / (η j / pairRate j + h) = 1 - r`. The vector
`f j = η j * c j / (η j + pairRate j * h)` is the only equilibrium with `0 ≤ f j ≤ c j`
and `∑ j, f j = 1 - r`.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §2, Definition 1, p. 6, and Eq. (6), p. 7; §3.1, Corollary 6,
p. 11)][fromion2023pairing]. -/
theorem_wanted overloaded_equilibrium (c : ι → ℝ) (pairRate η : ι → ℝ≥0) (r : ℝ)
    (hc : ∀ j, 0 < c j) (hcsum : ∑ j, c j = 1) (hr : r ∈ Set.Ioo 0 1)
    (hp : ∀ j, 0 < pairRate j) (hη : ∀ j, 0 < η j) :
    ∃! h : ℝ, 0 < h ∧
      (∑ j, c j * ((η j : ℝ) / pairRate j) / ((η j : ℝ) / pairRate j + h)) = 1 - r ∧
      ∀ f : ι → ℝ,
        ((∀ j, f j ∈ Set.Icc 0 (c j)) ∧ (∑ j, f j) = 1 - r ∧
          overloadedDrift c pairRate η f = 0) ↔
        ∀ j, f j = (η j : ℝ) * c j / ((η j : ℝ) + (pairRate j : ℝ) * h)

/-- **Critical first-order limit.** The agent count exactly equals the total particle
count `N`. The type fractions converge to positive `c j < 1` with sum one, and the pairing
and splitting rates are positive. The type-fraction sum is retained from the source; it
also follows by taking the limit in the sum of the normalized type counts. If the initial
free counts divided by `√N` converge to `f₀`, then at time `t / √N` the free counts divided
by `√N` converge to the nonnegative trajectory from `f₀` with drift
`c j * η j - pairRate j * f j * ∑ k, |f k|`. The derivative at zero is from the right.
On each finite interval the outer probability of any coordinate
error greater than `ε > 0` tends to zero. Its nonnegative equilibrium has coordinates
`c j * ρ j / √(∑ k, c k * ρ k)`, where `ρ j = η j / pairRate j`. Terms at `N = 0` are
immaterial to the limits.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3.2, Theorem 9, Eqs. (28)–(30), pp. 13–14)][fromion2023pairing].
The source does not prove the critical fluctuation limit of its Theorem 10 under that
theorem's assumptions; this statement concerns only the first-order limit. -/
theorem_wanted critical_limit (C : ℕ → ι → ℕ) (pairRate η : ι → ℝ≥0)
    (c f₀ : ι → ℝ) (initial : ∀ N, State (C N) N)
    (htotal : ∀ N, ∑ j, C N j = N)
    (hc : ∀ j, 0 < c j ∧ c j < 1) (_hcsum : ∑ j, c j = 1)
    (hp : ∀ j, 0 < pairRate j) (hη : ∀ j, 0 < η j)
    (hC : ∀ j, Tendsto (fun N => (C N j : ℝ) / N) atTop (𝓝 (c j)))
    (hinit : ∀ j, Tendsto (fun N => ((initial N).val j : ℝ) / Real.sqrt N) atTop (𝓝 (f₀ j))) :
    (∃ f : ℝ → ι → ℝ, f 0 = f₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt f (criticalDrift c pairRate η (f t)) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j, 0 ≤ f t j) ∧
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun N =>
          (ctmcInputMeasure (isRateMatrix_generator (C := C N) (A := N) pairRate η))
            {ω | ∃ t : ℝ≥0, t ≤ T ∧ ∃ j,
              ε < |((ctmcPath (generator pairRate η) (initial N) ω
                (t / NNReal.sqrt (N : ℝ≥0))).val j : ℝ) / Real.sqrt N - f t j|}) atTop (𝓝 0)) ∧
    ∀ f : ι → ℝ, ((∀ j, 0 ≤ f j) ∧ criticalDrift c pairRate η f = 0) ↔
      ∀ j, f j = c j * ((η j : ℝ) / pairRate j) /
        Real.sqrt (∑ k, c k * ((η k : ℝ) / pairRate k))

private noncomputable def criticalWeight (C : ι → ℕ) (pairRate η : ι → ℝ≥0)
    (x : State C (∑ j, C j)) : ℝ :=
  (∏ j, ((η j : ℝ) / pairRate j) ^ (x.val j : ℕ) * (Nat.choose (C j) (x.val j) : ℝ)) /
    (Nat.factorial (∑ j, (x.val j : ℕ)) : ℝ)

/-- **Critical reversible law.** With as many agents as particles, and strictly positive
pairing and splitting rates, the weight of the free-count vector `x` is the product over
particle types of `choose (C j) (x j) * (η j / pairRate j) ^ (x j)`, divided by the factorial
of the total free count. The sum of the weights is positive. Dividing by that sum gives
a probability vector in detailed balance for the generator and its transition matrices;
this vector is invariant at every nonnegative time.

Source: [Fromion, Robert and Zaherddine, *A Stochastic Analysis of Particle Systems with
Pairing* (arXiv v1, §3.2, Proposition 11, Eq. (36), p. 16)][fromion2023pairing]. -/
theorem_wanted critical_reversible_law (C : ι → ℕ) (pairRate η : ι → ℝ≥0)
    (hp : ∀ j, 0 < pairRate j) (hη : ∀ j, 0 < η j) :
    let Q := generator (C := C) (A := ∑ j, C j) pairRate η
    let Z := ∑ x, criticalWeight C pairRate η x
    let π := fun x => criticalWeight C pairRate η x / Z
    0 < Z ∧ (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧ IsDetailedBalance π Q ∧
      ∀ t ≥ 0, IsDetailedBalance π (ctmcTransition Q t) ∧
        Matrix.vecMul π (ctmcTransition Q t) = π

end WantedExt.Biology.Dynamics.ParticlePairingWanted
