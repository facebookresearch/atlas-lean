/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NetworkedInformationDisclosure

/-!
# Information disclosure with strictly concave safety probabilities

The target uses strict concavity on nonnegative efforts. The derivatives in the risk indices
are required only at the unilateral efforts where the sign conditions are imposed.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NetworkedInformationDisclosureWanted

open Domains.Biology.Epidemiology.NetworkedInformationDisclosure
open Set MathlibExt.GameTheory.NetworkPublicGoods MathlibExt.GameTheory.BinaryPersuasion
open MathlibExt.Economics.Risk (absoluteRiskAversion)
open scoped NNReal

/-- **Optimal information disclosure in a networked public-goods epidemic game.**
Pathak and Kulkarni's claims, with the page's distributed-equilibrium condition for safety:
on a finite simple graph, let the safety probabilities at high and low infection be increasing
and strictly concave on nonnegative efforts, with the high-infection probability of safety
strictly smaller. Let the unit cost be positive and less than the low-infection right marginal
benefit at zero. At each belief in `[0, 1]`, the nonnegative unilateral effort `e` equates
expected marginal benefit to cost and increases strictly with belief.

For any prior and binary signalling policy, select a Nash equilibrium after each signal
(posterior zero for a null signal). The greatest expected total effort is the independence
number times expected unilateral effort, attained by specialising on any maximum independent
set. The least is the minimum total effort at unit unilateral effort times expected unilateral
effort. Every distributed selection (all efforts positive) attains the latter. On a nonempty
graph admitting a distributed equilibrium, every distributed selection also attains the least
expected safety of a uniform vertex, the expected benefit at unilateral effort.

Write `B` for posterior mean benefit and `Δ` for high minus low benefit. For both effort
objectives use `R = A(Δ) - P(B)/2`, and for worst safety under the same existence condition use
`R - A(B)/2`, with absolute risk aversion `A` and prudence `P` evaluated at unilateral effort.
Signs require defined derivatives and nonzero denominators. Positivity at every posterior
induced with positive probability makes no disclosure optimal; negativity at all beliefs makes
full disclosure optimal. For both effort objectives a single negative-to-positive change of `R`
admits an optimal exaggeration, and the reverse change an optimal downplay.

Source: [S. Pathak and A. A. Kulkarni, *A Scalable Bayesian Persuasion Framework for Epidemic
Containment on Heterogeneous Networks* (arXiv:2207.11578v1, §3, Definitions 1–3, Assumptions 1–2,
Theorems 1–3 and Lemma 1) (not read; unverified)][pathak2022epidemic]. -/
theorem_wanted optimal_disclosure_of_strictConcaveOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : Bool → ℝ → ℝ) (c p : ℝ) (e : ℝ → ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) (hc : 0 < c) (hlow : c < derivWithin (b false) (Ici 0) 0)
    (hprob : ∀ i, MapsTo (b i) (Ici 0) (Icc 0 1)) (hmono : ∀ i, StrictMonoOn (b i) (Ici 0))
    (hconcave : ∀ i, StrictConcaveOn ℝ (Ici 0) (b i)) (hgap : ∀ x ≥ 0, b true x < b false x)
    (he : StrictMonoOn e (Icc 0 1)) (hfoc : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ e μ ∧
      (∀ i, DifferentiableAt ℝ (b i) (e μ)) ∧
      μ * deriv (b true) (e μ) + (1 - μ) * deriv (b false) (e μ) = c) :
    let B (μ x : ℝ) := μ * b true x + (1 - μ) * b false x
    let Δ := fun x => b true x - b false x
    let selection (π : Policy) (σ : Bool → V → ℝ≥0) :=
      ∀ s, (game G (B (posterior p π s)) c).IsNash (σ s)
    let distributed (π : Policy) (σ : Bool → V → ℝ≥0) :=
      selection π σ ∧ ∀ s, IsDistributed (σ s)
    let efforts (π : Policy) := expectedAggregateEffort p π '' {σ | selection π σ}
    let safety (π : Policy) (σ : Bool → V → ℝ≥0) :=
      ∑ s, signalProb p π s * (aggregateBenefit G (B (posterior p π s)) (σ s) / Fintype.card V)
    let safeties (π : Policy) := safety π '' {σ | selection π σ}
    let bestEffort (π : Policy) := ∀ ρ, sSup (efforts ρ) ≤ sSup (efforts π) ∧
      sInf (efforts ρ) ≤ sInf (efforts π)
    let bestSafety (π : Policy) := ∀ ρ, sInf (safeties ρ) ≤ sInf (safeties π)
    let R (μ : ℝ) := absoluteRiskAversion Δ (e μ) - absolutePrudence (B μ) (e μ) / 2
    let defined (μ : ℝ) := DifferentiableAt ℝ (deriv Δ) (e μ) ∧ deriv Δ (e μ) ≠ 0 ∧
      DifferentiableAt ℝ (deriv (B μ)) (e μ) ∧ deriv (deriv (B μ)) (e μ) ≠ 0 ∧
      DifferentiableAt ℝ (deriv (deriv (B μ))) (e μ)
    let disclosure (index : ℝ → ℝ) (optimal : Policy → Prop) :=
      ((∀ π s, 0 < signalProb p π s →
          defined (posterior p π s) ∧ 0 < index (posterior p π s)) →
        ∀ π : Policy, π.IsUninformative → optimal π) ∧
      ((∀ μ ∈ Icc (0 : ℝ) 1, defined μ ∧ index μ < 0) → optimal Policy.fullDisclosure)
    (∀ π : Policy,
      let high := G.indepNum * expectedUnilateralEffort e p π
      let low := minAggregateEffort G * expectedUnilateralEffort e p π
      IsGreatest (efforts π) high ∧
      (∀ S, G.IsMaximumIndepSet S →
        let σ := fun s => specializedProfile (e (posterior p π s)).toNNReal S
        selection π σ ∧ expectedAggregateEffort p π σ = high) ∧
      IsLeast (efforts π) low ∧
      ∀ σ, distributed π σ → expectedAggregateEffort p π σ = low) ∧
    disclosure R bestEffort ∧
    (Nonempty V → (∃ μ ∈ Icc (0 : ℝ) 1, ∃ x, (game G (B μ) c).IsNash x ∧ IsDistributed x) →
      (∀ π : Policy,
        let target := value p π (fun μ => B μ (e μ))
        IsLeast (safeties π) target ∧ ∀ σ, distributed π σ → safety π σ = target) ∧
      disclosure (fun μ => R μ - absoluteRiskAversion (B μ) (e μ) / 2) bestSafety) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      ((∀ μ ∈ Ioo 0 t, defined μ ∧ R μ < 0) → (∀ μ ∈ Ioo t 1, defined μ ∧ 0 < R μ) →
        ∃ π : Policy, π.IsExaggeration ∧ bestEffort π) ∧
      ((∀ μ ∈ Ioo 0 t, defined μ ∧ 0 < R μ) → (∀ μ ∈ Ioo t 1, defined μ ∧ R μ < 0) →
        ∃ π : Policy, π.IsDownplay ∧ bestEffort π))

end WantedExt.Biology.Epidemiology.NetworkedInformationDisclosureWanted
