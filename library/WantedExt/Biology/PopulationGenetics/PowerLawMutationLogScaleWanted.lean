/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

/-!
# Piecewise affine limit of log population sizes under power-law mutation

For the individual-based model of `Domains.Biology.PopulationGenetics.PowerLawMutationLogScale` with
the mutation probability `μ_K = K^{-1/α}`, `α ∉ ℕ`, a nonempty initial resident set and invasion
fitnesses of the non-resident traits all nonzero, the deterministic limit profile of the exponents
exists (`exists_limitProfile`: the inductive construction `IsLimitProfile`). If moreover the birth
rates are positive, the initial exponents converge in probability to `(1 - d(𝐯₀, w) / α)₊` and the
traits for which this limit is `0` are absent at time `0` with probability tending to one, then on
`[0, T ∧ T_0]` the exponents `β^K_w` converge in probability, uniformly, to the profile, and the
sizes `N^K_w(t log K) / K` converge, away from the time `0` and the invasion times, to the
Lotka–Volterra equilibria of the resident sets (`exponents_and_sizes_converge`).

## Corrections of the source

The preprint requires `f_{w,𝐯} ≠ 0` for every trait `w` and every set `𝐯`; for a resident `w` of `𝐯`
the invasion fitness vanishes, so the assumption is imposed on the traits that are not residents of
`𝐯` (`n̄_w(𝐯) = 0`), as on the page. In the stopping rule (b) the preprint asks that the system
have a unique stable equilibrium; the page asks a unique globally attractive stable equilibrium,
which is used here (`HasUniqueStableEquilibrium`). The convergence of the rescaled sizes is
asked at distance at least `δ > 0` from the invasion times and from the time `0`, since the
initial sizes are constrained only through the exponents: a resident that starts from
`K exp(-√(log K))` individuals has an initial exponent that tends to `1`, but reaches the order `K`
only after a time of order `√(log K)`.

Two hypotheses are added, because the limit fails without them. The birth rates are positive: a
trait without births has no mutant offspring, although the exponents of the profile are fed through
it. For traits `0 → 1 → 2 → 2` with `b = (2, 0, 0)`, `d = c = 1`, `α = 5/2`, the resident `0` and
initially about `K`, `K^{3/5}` and `K^{1/5}` individuals, the profile keeps the exponent `1/5` of
the trait `2`, but this trait has no births and dies out. And a trait whose initial exponent tends
to `0` is absent at time `0` with probability tending to one. The exponent `0` alone allows any
number of individuals of order `K^{o(1)}`; a single one of a trait with positive invasion fitness
that no mutation reaches starts, with positive probability, a population whose exponent grows, while
the exponent of the profile stays `0`. The source counts such traits as not living at time `0`.

## References

* L. Coquille, A. Kraut and C. Smadi, *Stochastic individual-based models with power law mutation
  rate on a general finite trait space*, Electron. J. Probab. 26 (2021), paper no. 123,
  <https://doi.org/10.1214/21-EJP693>, Theorem 2.7 and Proposition 2.8 (as cited by the page); read
  as the preprint arXiv:2003.03452v1 (March 2020), whose numbering is Section 2, Theorem 2.2 and
  Proposition 2.3; the published text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.PowerLawMutationLogScaleWanted

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Existence of the limit profile.** Let `α > 0` not be an integer, let the initial resident
set `𝐯₀` be nonempty, and let the invasion fitness `f_{w,𝐯}` of every trait `w` that is not a
resident of `𝐯` be nonzero, for every set `𝐯` with a unique globally attractive stable equilibrium
or a positive globally attractive equilibrium `n̄(𝐯)`. Then there are `T_0`, the arrival times of
the phases, the invasion times, the resident sets, their equilibria and the exponents `β`
satisfying `IsLimitProfile`.

Source: Coquille–Kraut–Smadi (2021), Theorem 2.7 (preprint: Theorem 2.2). -/
theorem_wanted exists_limitProfile (M : Model V) (α : ℝ) (hα : 0 < α) (hαN : ∀ n : ℕ, α ≠ n)
    (hf : ∀ (s : Finset V) (n : V → ℝ),
      (HasUniqueStableEquilibrium M s n ∨ HasPositiveAttractor M s n) → ∀ w, n w = 0 →
        invasionFitness M n w ≠ 0)
    (v₀ : Finset V) (hv₀ : v₀.Nonempty) :
    ∃ (T0 : ℝ≥0∞) (s : ℕ → ℝ≥0∞) (res : ℕ → Finset V) (eqm : ℕ → V → ℝ)
      (arr : ℕ → V → ℝ≥0∞) (β : V → ℝ → ℝ), IsLimitProfile M α v₀ T0 s res eqm arr β

/-- **Convergence of the exponents and of the rescaled sizes.** Under the hypotheses of
`exists_limitProfile` and for positive birth rates, let the processes `N^K` of `IsProcess`, with the
mutation probability `K^{-1/α}`, have exponents `β^K_w(0)` converging in probability to
`(1 - d(𝐯₀, w) / α)₊`, and let every trait `w` for which this limit is `0` be absent at time `0`
with probability tending to one. Then for every limit profile (`IsLimitProfile`: `T_0`, the arrival
times, the invasion times, the resident sets, their equilibria and the exponents `β`), every `T` and
`ε > 0`, the probability that `|β^K_w(t) - β_w(t)| > ε` for some `t ≤ T ∧ T_0` and some `w` tends to
`0` as `K → ∞`, and, for every `δ > 0`, the probability that `|N^K_w(t log K) / K - N_w(t)| > ε` for
some `t ≤ T ∧ T_0` at distance at least `δ` from the invasion times and from `0` tends to `0`, where
`N_w(t)` is the equilibrium of the resident set (`limitSize`).

Source: Coquille–Kraut–Smadi (2021), Theorem 2.7 and Proposition 2.8 (preprint: Theorem 2.2 and
Proposition 2.3). -/
theorem_wanted exponents_and_sizes_converge (M : Model V) (hb : ∀ v, 0 < M.b v) (α : ℝ)
    (hα : 0 < α) (hαN : ∀ n : ℕ, α ≠ n)
    (hf : ∀ (s : Finset V) (n : V → ℝ),
      (HasUniqueStableEquilibrium M s n ∨ HasPositiveAttractor M s n) → ∀ w, n w = 0 →
        invasionFitness M n w ≠ 0)
    (v₀ : Finset V) (hv₀ : v₀.Nonempty) (Ω : ℕ → Type) [∀ K, MeasurableSpace (Ω K)]
    (P : ∀ K, Measure (Ω K)) [∀ K, IsProbabilityMeasure (P K)] (X : ∀ K, ℝ≥0 → Ω K → V → ℕ)
    (hX : ∀ K : ℕ, 2 ≤ K → IsProcess M α (K : ℝ) (P K) (X K))
    (h0 : ∀ (w : V) (ε : ℝ), 0 < ε → Tendsto (fun K : ℕ =>
      P K {ω | ε < |exponent (K : ℝ) (X K) 0 w ω - initialExponent M α v₀ w|}) atTop (𝓝 0))
    (habsent : ∀ w : V, initialExponent M α v₀ w = 0 →
      Tendsto (fun K : ℕ => P K {ω | X K 0 ω w ≠ 0}) atTop (𝓝 0))
    (T0 : ℝ≥0∞) (s : ℕ → ℝ≥0∞) (res : ℕ → Finset V) (eqm : ℕ → V → ℝ) (arr : ℕ → V → ℝ≥0∞)
    (β : V → ℝ → ℝ) (hβ : IsLimitProfile M α v₀ T0 s res eqm arr β) :
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun K : ℕ =>
      P K {ω | ∃ (t : ℝ≥0) (w : V), ENNReal.ofReal t ≤ min (ENNReal.ofReal T) T0 ∧
        ε < |exponent (K : ℝ) (X K) t w ω - β w t|}) atTop (𝓝 0)) ∧
    (∀ (T : ℝ≥0) (ε δ : ℝ), 0 < ε → 0 < δ → Tendsto (fun K : ℕ =>
      P K {ω | ∃ (t : ℝ≥0) (w : V), ENNReal.ofReal t ≤ min (ENNReal.ofReal T) T0 ∧ δ ≤ t ∧
        (∀ k, s k < ⊤ → δ ≤ |(t : ℝ) - (s k).toReal|) ∧
        ε < |(X K (Real.toNNReal (Real.log K * t)) ω w : ℝ) / K -
          limitSize T0 s res eqm w t|}) atTop (𝓝 0))

end WantedExt.Biology.PopulationGenetics.PowerLawMutationLogScaleWanted
