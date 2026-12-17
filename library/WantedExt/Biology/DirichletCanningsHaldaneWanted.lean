/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Haldane's formula in Dirichlet-type Cannings models under moderately strong selection

The neutral Dirichlet-type paintbox `W_i = Y_i / ∑ Y_ℓ` is a Cannings model
(`MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings.CanningsModel`), in which each child
independently picks parent `i` with probability `W_i`. Under selection, wildtype weights are
reduced to `(1 - s_N) W_i`, and the number of beneficial individuals is a Markov chain on
`{0, …, N}` whose one-step law, given `k` beneficial individuals, is the `W`-mixture of the
binomial law `Bin(N, p_k(W))`. Boenkost, González Casanova, Pokalyuk and Wakolbinger (2021) show
that the fixation probability of a single beneficial mutant is asymptotically `2 s_N / ρ²` with
`ρ² = E[Y²] / E[Y]²`, the analogue of Haldane's `π(s) ∼ 2 s`
(`MathlibExt.Biology.PopulationGenetics.Haldane.tendsto_survivalProb_div`).

## References

* F. Boenkost, A. González Casanova, C. Pokalyuk, A. Wakolbinger, *Haldane's formula in Cannings
  models: the case of moderately strong selection*, J. Math. Biol. 83 (2021), 70.
  https://doi.org/10.1007/s00285-021-01698-9
-/

@[expose] public section

namespace WantedExt.Biology.DirichletCanningsHaldaneWanted

open MeasureTheory Filter Asymptotics

/-- The **Dirichlet-type paintbox** `W_i = y_i / ∑_ℓ y_ℓ` built from positive values
`y_1, …, y_N`. Real division returns `0` when the denominator is `0`, which happens only on a
null set when the `y_ℓ` are almost surely positive. -/
noncomputable def paintboxWeight {N : ℕ} (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  y i / ∑ ℓ, y ℓ

/-- The probability that a child picks a beneficial parent when the individuals `i < k` are
beneficial, the others are wildtype, and parent `i` is chosen with probability proportional to
`W i` if beneficial and to `(1 - s) W i` if wildtype:
`(∑_{i < k} W_i) / (∑_{i < k} W_i + (1 - s) ∑_{i ≥ k} W_i)`. The probability reading needs
`W_i ≥ 0` and `0 ≤ s ≤ 1`. Real division returns `0` at a zero denominator. -/
noncomputable def beneficialParentProb {N : ℕ} (s : ℝ) (k : ℕ) (W : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N with i.val < k, W i) /
    ((∑ i : Fin N with i.val < k, W i) + (1 - s) * ∑ i : Fin N with k ≤ i.val, W i)

/-- The one-generation transition matrix of the number of beneficial individuals in the
Dirichlet-type Cannings model with population size `N` and selection coefficient `s`, on the
states `0, …, N`. Its entry `(k, j)` is
`E[C(N, j) p_k(W)^j (1 - p_k(W))^(N - j)]`, the probability that a binomial
`Bin(N, p_k(W))` count equals `j`, averaged over the paintbox `W_i = Y_i / ∑ Y_ℓ` built from
independent `Y_1, …, Y_N` with common law `μ`, and `p_k(W)` is the probability of picking a
beneficial parent (`beneficialParentProb`). The binomial and probability readings need `μ` to
be a probability law of a positive variable and `0 ≤ s ≤ 1`, the model's setting; the definition
assumes neither. A nonintegrable integrand gives the junk value `0`. -/
noncomputable def transitionMatrix (μ : Measure ℝ) [SigmaFinite μ] (N : ℕ) (s : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun k j => ∫ y, ((N.choose j : ℕ) : ℝ) *
      beneficialParentProb s k (paintboxWeight y) ^ (j : ℕ) *
      (1 - beneficialParentProb s k (paintboxWeight y)) ^ (N - j)
    ∂(Measure.pi fun _ : Fin N => μ)

/-- The **fixation probability** `P(X_τ = N)` of a single beneficial mutant (`X_0 = 1`) in the
Dirichlet-type Cannings model with population size `N` and selection coefficient `s`:
`sup_g P(X_g = N) = sup_g (K^g)_{1, N}` for the transition matrix `K = transitionMatrix μ N s`
of the number of beneficial individuals, the paintboxes of distinct generations being
independent. In the model's setting (`μ` a probability law of a positive variable and
`0 ≤ s < 1`), this supremum equals `P(X_τ = N)` because `N` is absorbing, so the events
`{X_g = N}` increase to `{τ < ∞, X_τ = N}`. Outside that setting the real supremum of an
unbounded family is `0`. -/
noncomputable def fixationProb (μ : Measure ℝ) [SigmaFinite μ] (N : ℕ) (s : ℝ) : ℝ :=
  ⨆ g : ℕ, (transitionMatrix μ N s ^ g) 1 (Fin.last N)

/-- The ratio `E[Y²] / E[Y]²` for a random variable `Y` with law `μ`, that is,
`(∫ y² dμ) / (∫ y dμ)²`. When `E[Y²] < ∞`, this ratio is the source's `ρ²`, which it defines as
the large-`N` limit of the neutral offspring variance of the Dirichlet-type Cannings model
(Remark 1(c), Eq. (10)); that limit is not proved here. Nonintegrable integrals and division by
zero are totalized to `0`. -/
noncomputable def rhoSq (μ : Measure ℝ) : ℝ :=
  (∫ y, y ^ 2 ∂μ) / (∫ y, y ∂μ) ^ 2

/-- **Haldane's formula in Dirichlet-type Cannings models under moderately strong selection.**
Let `Y` be a random variable with law `μ`, `P(Y > 0) = 1` and `E e^{hY} < ∞` for some `h > 0`,
and let the population of size `N` evolve by the Dirichlet-type paintbox
`W_i = Y_i / ∑_ℓ Y_ℓ` (with `Y_1, …, Y_N` independent copies of `Y`, drawn afresh each
generation), wildtype weights reduced to `(1 - s_N) W_i`, and each of the `N` children picking
its parent independently with probability proportional to the modified weights and inheriting
its type. Fix `η ∈ (0, 1/4)` and suppose `N^{-1/2 + η} ≤ s_N ≤ N^{-η}` for every `N ≥ 1`. Then
the fixation probability of a single beneficial mutant satisfies
`P(X_τ = N) ∼ 2 s_N / ρ²` as `N → ∞`, where `ρ² = E[Y²] / E[Y]²`.

The constant case `Y ≡ c` is the Wright–Fisher model (`ρ² = 1`); `Y ∼ Gamma(κ)` gives the
Dirichlet`(κ, …, κ)` paintbox with `ρ² = 1 + 1/κ`.

Source: F. Boenkost, A. González Casanova, C. Pokalyuk, A. Wakolbinger, *Haldane's formula in
Cannings models: the case of moderately strong selection*, J. Math. Biol. 83 (2021), 70,
https://doi.org/10.1007/s00285-021-01698-9 (the selection model of Sect. 2.2–2.3, Eqs. (4)–(6);
Definition 1, Eqs. (7), (8), (10), (12) and Theorem 1). -/
theorem_wanted fixationProb_isEquivalent_two_mul_div_rhoSq
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ y ∂μ, 0 < y)
    (hexp : ∃ h : ℝ, 0 < h ∧ Integrable (fun y => Real.exp (h * y)) μ)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (s : ℕ → ℝ)
    (hs : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (-(1 / 2 : ℝ) + η) ≤ s N ∧ s N ≤ (N : ℝ) ^ (-η)) :
    (fun N => fixationProb μ N (s N)) ~[atTop] fun N => 2 * s N / rhoSq μ

end WantedExt.Biology.DirichletCanningsHaldaneWanted
