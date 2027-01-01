/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MigrationSelection
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Defs
public import MathlibExt.Probability.Distributions.Dirichlet

/-!
# Stochastic search variable selection over migration graphs

`stochasticSearchVariableSelection` asks for the graph and rate priors, joint target weight
and proposal kernels. The Bernoulli model motivates the count distribution **before**
truncation. Independence of the switches is not imposed on the connected graphs.

The discrete-trait model supplies `rateGraph` and `posteriorWeight`. We use its generator
with masked exchangeabilities, not the strict positivity hypothesis of the dense model.
-/

@[expose] public section

namespace WantedExt.Biology.MigrationSelectionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal symmDiff
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Cslib.Bioinformatics.Phylogenetics.CircularSplits (TaxonPair)
open Domains.Biology.Phylogenetics.MigrationSelection (migrationGenerator)
open WantedExt.Biology.PhylogeographicDiffusionWanted
  (rateGraph posteriorWeight NonnegativeLengths tipLabels)

/-- Real coordinates for pair magnitudes, site frequencies, multiplier, tree and clock.
`B` and `C` count the real parameters in the chosen tree and clock parameterizations. -/
abbrev Coordinates (K B C : ℕ) :=
  (TaxonPair K → ℝ) × (Fin K → ℝ) × ℝ × (Fin B → ℝ) × (Fin C → ℝ)

/-- The joint proposal space, including candidates that will have zero target weight. -/
abbrev SearchState (K B C : ℕ) := Set (TaxonPair K) × Coordinates K B C

/-- Data returned by the variable selection construction. `trials` is the untruncated
family at varying site counts. The other fields are for a single `K`-site model. -/
structure SearchData (K B C : ℕ) where
  /-- The untruncated switch-set laws `trials k q`, at `k` sites and switch probability `q`. -/
  trials : ∀ k : ℕ, unitInterval → Measure (Set (TaxonPair k))
  /-- The Poisson parameter of the graph prior. -/
  intensity : ℝ≥0
  /-- The graph prior, on sets of selected pairs. -/
  graph : Measure (Set (TaxonPair K))
  /-- The magnitude prior `magnitudes δ` given the set `δ` of selected pairs. -/
  magnitudes : Set (TaxonPair K) → Measure (TaxonPair K → ℝ)
  /-- The frequency prior. -/
  frequencies : Measure (Fin K → ℝ)
  /-- The joint target weight of a search state. -/
  weight : SearchState K B C → ℝ
  /-- The proposal kernel that flips one pair sampled from the supplied law. -/
  flip : PMF (TaxonPair K) → Kernel (SearchState K B C) (SearchState K B C)
  /-- The proposal kernel that adds a random increment, drawn from the supplied law, to the
  continuous coordinates, leaving fixed frequencies unchanged. -/
  walk : ProbabilityMeasure (Coordinates K B C) → Kernel (SearchState K B C) (SearchState K B C)

/-- **Stochastic search variable selection over migration graphs.** For `K = n + 2` sites,
a set `δ` of unordered pairs records exactly the switches equal to one. With positive
magnitudes `θ`, positive normalized frequencies `π` and multiplier `μ > 0`, the reversible
rate from `a` to `b ≠ a` is `μ * (θ {a,b} * π b)` on selected pairs and zero otherwise.

Before truncation, the switches are independent Bernoulli trials with common probability
`q`. Their sum has the binomial law with `E = K * (K - 1) / 2` trials. As `E` grows, `q → 0`
and `E * q → r`, its point probabilities converge to those of the Poisson law of mean `r`.
For fixed `K` take the Poisson count restricted to `[K - 1, E]`, retaining equal weights
among connected configurations of each size. Only connected graphs have positive mass.
Choose the positive Poisson parameter to give mass `1/2` to the count `K - 1` for `K ≥ 3`.
At `K = 2` the sole connected graph necessarily has mass one, so calibration is impossible.

Given the switches the unnormalized magnitudes are independent gamma variables of positive
shape `α` and positive rates `β (d e)` at centroid distances `d e`. On the observed distances
the rate profile is constant or strictly increasing (decreasing means). These restrictions
on `α` and `β` specify the priors even though the formulas can be written without them.
The mean and variance at rate `b` are `α / b` and `α / b²`; shape one gives exponential laws.
The frequency prior is flat on the simplex when `estimate` is true, and a point mass at
uniform weights otherwise.

For tip locations `Y`, alignment `D`, sequence generator `Qseq` and root law `ρseq`, the
joint weight uses `posteriorWeight` with the graph mass times the gamma densities, relative
to the frequency prior. `tree` decodes the tree coordinates; the other inputs give the tree,
sequence and parameter prior factors. The weight is zero outside the parameter domain,
including trees with negative lengths or incorrect labels. Proposals on this joint state
flip one pair sampled from the supplied law or add a random increment to the continuous
coordinates, leaving fixed frequencies unchanged. These are proposal kernels, not a choice
of acceptance rule or a claim of convergence.

Source: [P. Lemey, A. Rambaut, A. J. Drummond and M. A. Suchard, *Bayesian phylogeography
finds its roots* (Methods, Bayesian stochastic search variable selection, prior specification
and distance informed prior, Eqs. (4)–(5))][lemey2009roots] (not read; unverified). -/
public def_wanted stochasticSearchVariableSelection (n B C : ℕ) {A N M : ℕ}
    (α : ℝ) (β : ℝ≥0 → ℝ) (d : TaxonPair (n + 2) → ℝ≥0) (estimate : Bool)
    (_hα : 0 < α) (_hβ : ∀ e, 0 < β (d e))
    (_hprofile : (∀ e f, β (d e) = β (d f)) ∨ StrictMonoOn β (Set.range d))
    (Y : Fin N → Fin (n + 2)) (D : Fin M → Fin N → Fin A)
    (Qseq : Matrix (Fin A) (Fin A) ℝ) (hSeq : IsRateMatrix Qseq) (ρseq : PMF (Fin A))
    (tree : (Fin B → ℝ) → BranchLengthTree (Fin N))
    (pTree : BranchLengthTree (Fin N) → (Fin C → ℝ) → ℝ≥0) (pSeq : ℝ≥0)
    (pParam : ℝ → (Fin C → ℝ) → ℝ≥0) :
    let K := n + 2
    let edges := fun k : ℕ => k * (k - 1) / 2
    let uniform := fun _ : Fin K => (K : ℝ)⁻¹
    let rate := fun e => β (d e)
    {s : SearchData K B C //
      (∀ k q, s.trials k q = setBernoulli Set.univ q ∧
        Fintype.card (TaxonPair k) = edges k ∧
        (s.trials k q).map Set.ncard = binomial (edges k) q) ∧
      (∀ (k : ℕ → ℕ) (q : ℕ → unitInterval) (r : ℝ≥0),
        Tendsto (fun i => edges (k i)) atTop atTop →
        Tendsto (fun i => (q i : ℝ)) atTop (𝓝 0) →
        Tendsto (fun i => (edges (k i) : ℝ) * q i) atTop (𝓝 (r : ℝ)) →
        ∀ v, Tendsto (fun i => ((s.trials (k i) (q i)).map Set.ncard).real {v}) atTop
          (𝓝 ((poissonMeasure r).real {v}))) ∧
      0 < s.intensity ∧ IsProbabilityMeasure s.graph ∧
      s.graph.map Set.ncard = ProbabilityTheory.cond (poissonMeasure s.intensity)
        (Set.Icc (K - 1) (edges K)) ∧
      s.graph.real {δ | δ.ncard = K - 1} = (if K = 2 then 1 else 1 / 2) ∧
      (∀ δ δ', δ.ncard = δ'.ncard → 0 < s.graph {δ} → 0 < s.graph {δ'} →
        s.graph {δ} = s.graph {δ'}) ∧
      (∀ δ, s.magnitudes δ = Measure.pi (fun e => gammaMeasure α (rate e)) ∧
        IsProbabilityMeasure (s.magnitudes δ) ∧
        (∀ e, (∫ θ, θ e ∂s.magnitudes δ) = α / rate e ∧
          variance (fun θ => θ e) (s.magnitudes δ) = α / rate e ^ 2) ∧
        (α = 1 → s.magnitudes δ = Measure.pi (fun e => expMeasure (rate e)))) ∧
      s.frequencies = (if estimate then dirichletMeasure (fun _ => 1)
        else Measure.dirac uniform) ∧
      (∀ δ θ π μ, (∀ e, 0 < θ e) → (∀ a, 0 < π a) → ∑ a, π a = 1 → 0 < μ →
        let Q := migrationGenerator δ θ π μ
        IsRateMatrix Q ∧ IsDetailedBalance π Q ∧ (0 < s.graph {δ} ↔ (rateGraph Q).Connected)) ∧
      (∀ δ θ π μ t c,
        let τ := tree t
        let valid := (∀ e, 0 < θ e) ∧ (∀ a, 0 < π a) ∧ ∑ a, π a = 1 ∧
          (estimate = false → π = uniform) ∧ 0 < μ ∧ NonnegativeLengths τ ∧
          (tipLabels τ).Perm (List.ofFn fun a : Fin N => a)
        let w := s.weight (δ, θ, π, μ, t, c)
        (¬valid → w = 0) ∧ (valid →
          ∃ (hQ : IsRateMatrix (migrationGenerator δ θ π μ)) (ρ : PMF (Fin K)),
            (∀ a, ρ a = ENNReal.ofReal (π a)) ∧
            w = posteriorWeight hQ hSeq ρ ρseq τ D Y (pTree τ c)
              (s.graph.real {δ} * ∏ e, gammaPDFReal α (rate e) (θ e)) (pSeq : ℝ) (pParam μ c))) ∧
      (∀ p, IsMarkovKernel (s.flip p) ∧ ∀ δ x,
        s.flip p (δ, x) = p.toMeasure.map (fun e => (δ ∆ {e}, x))) ∧
      (∀ ν, IsMarkovKernel (s.walk ν) ∧ ∀ δ θ π μ t c,
        s.walk ν (δ, θ, π, μ, t, c) = (ν : Measure (Coordinates K B C)).map
          (fun (u, v, w, y, z) => (δ, θ + u, if estimate then π + v else π, μ + w, t + y, c + z)))}

end WantedExt.Biology.MigrationSelectionWanted
