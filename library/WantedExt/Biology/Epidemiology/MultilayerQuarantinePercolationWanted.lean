/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EarlyEpidemicFinalSize
public import MathlibExt.Probability.BranchingProcess.GaltonWatson

/-!
# Reproduction and extinction on multilayer contact trees with quarantine

This module states the reproduction-number, extinction, and isolation-threshold theorem for an
epidemic on a locally tree-like multilayer contact network.

## Reference

G. Oliveira, "Early epidemic spread, percolation and Covid-19", Journal of Mathematical Biology
(2020), Sections 2–4, Propositions 1–2, Remarks 3–4, and Theorems 3–4,
https://doi.org/10.1007/s00285-020-01539-1.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.MultilayerQuarantinePercolationWanted

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open MathlibExt.Probability
open MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize (offspringMean offspringVar)

/-- Mean degree for a probability law with finite first moment. The integral is defined to be
zero when the degree is not integrable. -/
abbrev degreeMean (μ : Measure ℕ) : ℝ := offspringMean μ

/-- Degree variance for a probability law with finite second moment. In general this is the
integral of the squared deviation from `degreeMean`, with value zero for a nonintegrable
integrand. -/
abbrev degreeVariance (μ : Measure ℕ) : ℝ := offspringVar μ

/-- Probability generating function of a contact-layer degree law. -/
abbrev layerPGF (μ : Measure ℕ) : ℝ → ℝ := pgf id μ

/-- Parameters and offspring laws of the multilayer contact-tree branching model. -/
structure Model (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Independent degree law of each contact layer. -/
  degreeLaw : ι → Measure ℕ
  /-- Independent transmission probability along an edge of each layer. -/
  transmission : ι → ℝ
  /-- Probability of detection and complete isolation before transmission. -/
  quarantine : ℝ
  /-- Offspring law for a typical infected individual reached along an edge. -/
  reachedOffspring : Measure ℕ
  /-- Offspring law for patient zero. -/
  rootOffspring : Measure ℕ
  /-- Every layer degree law is a probability measure. -/
  degree_probability : ∀ i, IsProbabilityMeasure (degreeLaw i)
  /-- Every layer has a finite second moment. -/
  degree_sq_integrable : ∀ i, Integrable (fun k : ℕ => (k : ℝ) ^ 2) (degreeLaw i)
  /-- Every layer transmissibility is a probability. -/
  transmission_mem : ∀ i, transmission i ∈ Icc (0 : ℝ) 1
  /-- Quarantine is a probability. -/
  quarantine_mem : quarantine ∈ Icc (0 : ℝ) 1
  /-- The excess-degree offspring law is a probability measure. -/
  reached_probability : IsProbabilityMeasure reachedOffspring
  /-- The patient-zero offspring law is a probability measure. -/
  root_probability : IsProbabilityMeasure rootOffspring

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total mean degree across all contact layers. -/
def totalMean (M : Model ι) : ℝ := ∑ i, degreeMean (M.degreeLaw i)

/-- The degree PGF in layer `i`, evaluated after Bernoulli transmission thinning. -/
def thinnedLayerPGF (M : Model ι) (i : ι) (s : ℝ) : ℝ :=
  layerPGF (M.degreeLaw i) (1 - M.transmission i + M.transmission i * s)

/-- Offspring PGF of patient zero before quarantine: the product of the independently thinned
layer PGFs. -/
def rootFreePGF (M : Model ι) (s : ℝ) : ℝ := ∏ i, M.thinnedLayerPGF i s

/-- For positive total mean degree and `s ∈ [0, 1]`, the excess-degree offspring PGF before
quarantine. Reaching a vertex through layer `i` contributes the derivative of that layer's degree
PGF and the ordinary degree PGFs of all other layers; the mixture weights and size-biasing cancel to
the displayed division by the total mean degree. -/
def reachedFreePGF (M : Model ι) (s : ℝ) : ℝ :=
  (∑ i, derivWithin (layerPGF (M.degreeLaw i))
      (Iic 1) (1 - M.transmission i + M.transmission i * s) *
    ∏ j ∈ Finset.univ.erase i, M.thinnedLayerPGF j s) / M.totalMean

/-- Reproduction number without quarantine, in terms of the means and variances of the independent
layer degrees. -/
def freeR0 (M : Model ι) : ℝ :=
  ∑ j, M.transmission j * degreeMean (M.degreeLaw j) * (1 - 1 / M.totalMean) +
    ∑ j, M.transmission j * degreeVariance (M.degreeLaw j) / M.totalMean

/-- Reproduction number after complete isolation with probability `Q`. -/
def R0 (M : Model ι) : ℝ := (1 - M.quarantine) * M.freeR0

/-- Fixed points in `[0,1]` of the reached-individual offspring PGF. -/
def fixedPoints (M : Model ι) : Set ℝ :=
  {s | s ∈ Icc (0 : ℝ) 1 ∧ pgf id M.reachedOffspring s = s}

/-- Extinction probability of the edge-started Galton–Watson process. -/
abbrev reachedExtinction (M : Model ι) : ℝ :=
  GaltonWatson.extinctionProb M.reachedOffspring

/-- Extinction probability of the outbreak started from patient zero. -/
def rootExtinction (M : Model ι) : ℝ :=
  pgf id M.rootOffspring M.reachedExtinction

/-- **Reproduction number and extinction on multilayer contact trees with quarantine.** Assume
that the total mean degree is positive and that on `[0, 1]` the two quarantined offspring PGFs are
the mixtures of their explicitly constructed free PGFs with a zero-offspring event of probability
`Q`. Then the edge-started Galton–Watson process has reproduction
number `(1-Q) R₀_free`; its extinction probability is the least PGF fixed point in `[0,1]`, and
patient-zero extinction is the value of the root PGF at that probability. Outside the deterministic
one-child case the PGF has at most two fixed points in `[0,1]`, and extinction is certain exactly at
or below threshold. Both extinction probabilities are at least `Q`; for positive `R₀_free`,
containment is equivalent to `Q ≥ 1 - 1 / R₀_free`. Extinction is certain for every `Q` when
`R₀_free = 0`, and `R₀_free = 3` gives the threshold `Q ≥ 2/3`.

Source: Oliveira (2020), Sections 2–4, Propositions 1–2, Remarks 3–4, and Theorems 3–4. -/
theorem_wanted reproduction_extinction_and_quarantine_threshold (M : Model ι)
    (htotal : 0 < M.totalMean)
    (hreached : ∀ s ∈ Icc (0 : ℝ) 1,
      pgf id M.reachedOffspring s =
        M.quarantine + (1 - M.quarantine) * M.reachedFreePGF s)
    (hroot : ∀ s ∈ Icc (0 : ℝ) 1,
      pgf id M.rootOffspring s =
        M.quarantine + (1 - M.quarantine) * M.rootFreePGF s)
    (hnd : M.reachedOffspring {1} ≠ 1) :
    HasDerivWithinAt (pgf id M.reachedOffspring) M.R0 (Iic 1) 1 ∧
      GaltonWatson.mean M.reachedOffspring = ENNReal.ofReal M.R0 ∧
      IsLeast M.fixedPoints M.reachedExtinction ∧
      M.fixedPoints.encard ≤ 2 ∧
      (M.R0 ≤ 1 → M.reachedExtinction = 1 ∧ M.rootExtinction = 1) ∧
      (1 < M.R0 → 0 < pgf id M.reachedOffspring 0 →
        M.reachedExtinction ∈ Ioo (0 : ℝ) 1 ∧ M.rootExtinction ∈ Ioo (0 : ℝ) 1) ∧
      M.quarantine ≤ M.reachedExtinction ∧ M.quarantine ≤ M.rootExtinction ∧
      (M.rootExtinction = 1 ↔ M.R0 ≤ 1) ∧
      (0 < M.freeR0 → (M.R0 ≤ 1 ↔ 1 - 1 / M.freeR0 ≤ M.quarantine)) ∧
      (M.freeR0 = 0 → M.reachedExtinction = 1 ∧ M.rootExtinction = 1) ∧
      (M.freeR0 = 3 → (M.R0 ≤ 1 ↔ (2 / 3 : ℝ) ≤ M.quarantine))

end Model

end WantedExt.Biology.Epidemiology.MultilayerQuarantinePercolationWanted
