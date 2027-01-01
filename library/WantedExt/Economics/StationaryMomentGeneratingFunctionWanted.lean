/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.MarkovMultiplicativeProcessWithReset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# The stationary moment generating function of a Markov multiplicative process with reset

The process, its transition kernel, the moment matrix `A(z)`, the domain `𝓘_-`, Assumption 1,
the stationary type distribution `p` and the reset probability `r` are those of
`Domains.Economics.MarkovMultiplicativeProcessWithReset`. This file states that, for a stationary
law of size and type of a process satisfying Assumption 1 and for `z ∈ 𝓘_-`, the matrix
`I - A(z)` is invertible, each moment `𝔼[S_t ^ z 1(J_t = n)]` is finite and is the `n`-th entry
of the row vector `r ϖᵀ (I - A(z))⁻¹`, and `𝔼[S_t ^ z]` is finite and equals
`r ϖᵀ (I - A(z))⁻¹ 1`, where `ϖ` is the distribution of types upon reset.
-/

open MeasureTheory Matrix
open scoped ENNReal

namespace WantedExt.Economics.StationaryMomentGeneratingFunctionWanted

open MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted

/-- **The stationary moment generating function.** Let `d` be the data of a Markov
multiplicative process with reset on `N` types (`ResetData`) satisfying Assumption 1
(`AssumptionOne d`), let `κ` be its transition kernel (`IsResetKernel d κ`), and let `μ` be a
stationary law of size and type (`IsStationaryLaw κ μ`), so that `(S_t, J_t)` has law `μ` at
every time. Let `z ∈ 𝓘_-` (`hz : z ∈ subcriticalDomain d`): every growth moment is finite at `z`
and the moment matrix `A(z)` (`momentMatrix`, at the finiteness witness `Exists.fst hz`) has
spectral radius below one. Write `p` for the type marginal of `μ` (`typeProbabilities μ`),
`r = ∑ n, p n q n` for the probability of reset (`resetRate d p`), with `q n` the probability of
reset from type `n` (`resetProbability d n`), and `ϖ` for the distribution of types upon reset
(`d.resetTypes`). Then:

* the matrix `I - A(z)` is invertible;
* for every type `n`, the moment `𝔼[S_t ^ z 1(J_t = n)]`, the lower integral of `S ^ z` over the
  states of type `n`, is finite, and the row vector of these moments is `r ϖᵀ (I - A(z))⁻¹`;
* consequently `𝔼[S_t ^ z]` is finite and equals `r ϖᵀ (I - A(z))⁻¹ 1`.

Source: B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven
by Markov multiplicative processes", Econometrica 90 (2022), 1811–1833, Section 4,
Proposition 4, and Appendix A, Lemma 2. -/
public theorem_wanted stationary_moment_generating_function {N : ℕ} (d : ResetData N)
    (hd : AssumptionOne d) {κ : ProbabilityTheory.Kernel (State N) (State N)}
    (hκ : IsResetKernel d κ) {μ : ProbabilityMeasure (State N)} (hμ : IsStationaryLaw κ μ)
    {z : ℝ} (hz : z ∈ subcriticalDomain d) :
    let A := momentMatrix d ⟨z, Exists.fst hz⟩
    let r := resetRate d (typeProbabilities μ)
    let ϖ : Fin N → ℝ := fun n => ((d.resetTypes : Measure (Fin N)) {n}).toReal
    let L : Fin N → ℝ≥0∞ := fun n =>
      ∫⁻ x in {x : State N | x.2 = n}, ENNReal.ofReal (x.1.val ^ z) ∂(μ : Measure (State N))
    IsUnit (1 - A) ∧
      (∀ n, L n ≠ ⊤ ∧ (L n).toReal = ((r • ϖ) ᵥ* (1 - A)⁻¹) n) ∧
      (∫⁻ x, ENNReal.ofReal (x.1.val ^ z) ∂(μ : Measure (State N))) ≠ ⊤ ∧
      (∫⁻ x, ENNReal.ofReal (x.1.val ^ z) ∂(μ : Measure (State N))).toReal =
        ((r • ϖ) ᵥ* (1 - A)⁻¹) ⬝ᵥ fun _ => 1

end WantedExt.Economics.StationaryMomentGeneratingFunctionWanted
