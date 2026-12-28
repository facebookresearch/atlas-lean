/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.FiniteMarkovChain

open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

variable {M : ℕ}

local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

/-- **Geometric tail and finite mean of the absorption time.** Let `P` be a stochastic matrix on
`Fin (M + 1)`, and let `A` be closed, so that `P(a, y) = 0` for `a ∈ A` and `y ∉ A`. Under the
canonical law `ℙ_x` started at `x`, the coordinate process is a finite Markov chain with transition
matrix `P`. Let `T = inf {n ≥ 0 : X_n ∈ A}`, with `inf ∅ = ∞`, and assume `ℙ_x(T < ∞) > 0` for
every `x ∉ A`. There exist `N ≥ 1` and `0 < δ < 1`, independent of `x`, such that
`ℙ_x(T > mN) ≤ (1 - δ)^m` for all states `x` and `m : ℕ`. The mean of `T` is finite from every
state, and `T = 0` almost surely for starts in `A`. The first-entry conclusions do not require
closedness.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Exercise 5.2.6, p. 280,
and Exercise 5.2.11(ii)–(iii), p. 281 (not read; unverified).

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed. (2017), Lemma 1.13, pp. 10–11, equations (1.17)–(1.18) (not read; unverified). -/
theorem exists_geometric_absorption_tail (P : StochasticMatrix M) (A : Set (Fin (M + 1)))
    (_hclosed : ∀ a ∈ A, ∀ y ∉ A, P.prob a y = 0)
    (hA : ∀ x ∉ A, 0 < ℙ[P, x]
      {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) A 0 ω < ⊤}) :
    let X (n : ℕ) (ω : ℕ → Fin (M + 1)) := ω n
    let T := hittingAfter X A 0
    (∀ x, IsFiniteMarkovChain X P Filtration.piLE (ℙ[P, x])) ∧
      (∃ (N : ℕ) (δ : ℝ), 1 ≤ N ∧ 0 < δ ∧ δ < 1 ∧
        (∀ x (m : ℕ), ℙ[P, x] {ω | ((m * N : ℕ) : WithTop ℕ) < T ω} ≤
          ENNReal.ofReal ((1 - δ) ^ m)) ∧
        ∀ x, ∫⁻ ω, ENat.toENNReal (T ω) ∂ℙ[P, x] < ⊤) ∧
      ∀ x ∈ A, ∀ᵐ ω ∂ℙ[P, x], T ω = 0 := by
  refine ⟨isFiniteMarkovChain_markovChainMeasure P,
    exists_measure_lt_hittingAfter_le_pow P A hA, ?_⟩
  intro x hx
  filter_upwards [ae_eval_zero_markovChainMeasure P x] with ω hω
  exact (hittingAfter_coord_eq_coe_iff A ω 0).2 ⟨by simpa only [hω] using hx,
    fun k hk => (Nat.not_lt_zero k hk).elim⟩

end MathlibExt.Probability.FiniteMarkovChain
