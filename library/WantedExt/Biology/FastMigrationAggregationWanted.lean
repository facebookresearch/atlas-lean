/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.FastMigrationAggregation
public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe
public import MathlibExt.Probability.FiniteMarkovChain
public import MathlibExt.Probability.MarkovChainConstruction
public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-! # Stochastic growth and logarithmic variance under fast migration -/

@[expose] public section

namespace WantedExt.Biology.FastMigration

open Domains.Biology.FastMigration Filter Matrix MeasureTheory ProbabilityTheory Topology
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.MarkovChainConstruction
open WantedExt.Biology.Ecology.WeakErgodicityWanted (forwardProduct)

/-- The growth law for real projection matrices `B`, real growth factor `λ`, and real scale `σ`.
The environmental transition matrix `P` is row-stochastic on `e+1` states.
The population dimension `n` is positive.
Every projection matrix is entrywise nonnegative.
Every column of every projection matrix has a strictly positive entry. Thus a nonzero
nonnegative population has positive total mass after every projection.
The predicate requires `λ > 0` and `σ ≥ 0`.
The assertions below hold for every initial probability law of the homogeneous environment.
They hold for every nonzero, entrywise nonnegative initial population `x₀` of dimension `n`.
Writing `Lₜ = log (∑ᵢ (B_{τₜ} ⋯ B_{τ₁} x₀)ᵢ)`, it requires `Lₜ/t → log λ` almost surely,
`E[Lₜ]/t → log λ`, and `Var[Lₜ]/t → σ²`. If `σ > 0`, it also requires
`(Lₜ − t log λ)/(√t σ)` to tend in distribution to a standard normal.
The empty product is the identity; the limits ignore time zero.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, App. A,
Thm. 1 and App. B, formulas immediately before Thm. 3. -/
def HasGrowthLaw {e n : ℕ} (P : StochasticMatrix e) (B : Fin (e + 1) → Matrix (Fin n) (Fin n) ℝ)
    (growth σ : ℝ) : Prop :=
  0 < n ∧ (∀ η i j, 0 ≤ B η i j) ∧ (∀ η j, ∃ i, 0 < B η i j) ∧
    0 < growth ∧ 0 ≤ σ ∧ ∀ (ν : Measure (Fin (e + 1))) [IsProbabilityMeasure ν]
    (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
    let μ := markovChainMeasure (finiteChainKernel P) ν
    let L (t : ℕ) (ω : ℕ → Fin (e + 1)) :=
      Real.log (∑ i, (forwardProduct (fun s => B (ω (s + 1))) t *ᵥ x) i)
    (∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => L t ω / t) atTop (𝓝 (Real.log growth))) ∧
    Tendsto (fun t : ℕ => (∫ ω, L t ω ∂μ) / t) atTop (𝓝 (Real.log growth)) ∧
    Tendsto (fun t : ℕ => variance (L t) μ / t) atTop (𝓝 (σ ^ 2)) ∧
    (0 < σ → TendstoInDistribution (fun (t : ℕ) ω => (L t ω - t * Real.log growth) /
      (Real.sqrt t * σ)) atTop id (fun _ => μ) (gaussianReal 0 1))

/-- The full growth factors and scaled logarithmic standard deviations converge to their
reduced values. The reduced system and all sufficiently fast full systems satisfy `HasGrowthLaw`:
the constants are independent of both initial laws and nonzero nonnegative initial populations,
and a standard normal limit is asserted only for positive variance.

The reduced dimension satisfies `0 < q < N`.
The environmental chain is homogeneous on a finite nonempty state space.
Its transition matrix is primitive (irreducibility and aperiodicity).
For all sufficiently large `k`, every entry of every `Hₖ,η` is nonnegative.
For each environment `η`, `Hₖ,η → Dη G`, with the same `G` for all `η`.
Every `Dη` and `G` are entrywise nonnegative.
Every row of each `Dη` has a positive entry.
Every column of `G` has a positive entry.
For some `g > 0`, every length-`g` product of reduced matrices `G Dη` is strictly positive.
Sources: Sanz and Bravo de la Parra, *Stochastic matrix metapopulation models with fast migration:
Re-scaling survival to the fast scale*, Ecological Modelling 418 (2020), 108829,
§2.2 (5), App. A, Thm. 1 and App. B, Hypotheses 1–3, Prop. 2 and Thm. 3,
https://doi.org/10.1016/j.ecolmodel.2019.108829. -/
public theorem_wanted growth_and_log_variance_limit {e N q : ℕ} (hq : 0 < q) (hdim : q < N)
    (P : StochasticMatrix e) (hP : P.IsErgodic)
    (H : ℕ → Fin (e + 1) → Matrix (Fin N) (Fin N) ℝ)
    (D : Fin (e + 1) → Matrix (Fin N) (Fin q) ℝ) (G : Matrix (Fin q) (Fin N) ℝ)
    (hH : ∀ᶠ k in atTop, ∀ η i j, 0 ≤ H k η i j)
    (hlim : ∀ η, Tendsto (fun k => H k η) atTop (𝓝 (D η * G)))
    (hD : ∀ η i a, 0 ≤ D η i a) (hG : ∀ a j, 0 ≤ G a j)
    (hr : ∀ η i, ∃ a, 0 < D η i a) (hc : ∀ j, ∃ a, 0 < G a j)
    (herg : ∃ g > 0, PositiveProducts (fun η => G * D η) g) :
    ∃ (growthHat σhat : ℝ) (growth σ : ℕ → ℝ), HasGrowthLaw P (fun η => G * D η) growthHat σhat ∧
      (∀ᶠ k in atTop, HasGrowthLaw P (H k) (growth k) (σ k)) ∧
      Tendsto growth atTop (𝓝 growthHat) ∧ Tendsto σ atTop (𝓝 σhat)

end WantedExt.Biology.FastMigration
