/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace WantedExt.Biology.IBDPseudolikelihoodWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators

/-- IBD summaries for a pair of haploid parasites with $C$ chromosomes: `total`, the genome-wide
IBD fraction, in $[0, 1]$; for each chromosome $i < C$, `longest i`, the longest IBD segment as a
fraction of the chromosome, in $[0, 1]$, and `segments i`, the number of IBD segments (Wong et al.
2025, Methods). -/
structure IBDFeatures (C : ℕ) where
  total : unitInterval
  longest : Fin C → unitInterval
  segments : Fin C → ℕ

/-- Positive shape parameters of a fitted Beta distribution. -/
structure BetaShapes where
  alpha : ℝ
  beta : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta

/-- Supplied simulation-fitting procedures. `betaFit data` is the pair of Beta shape parameters
fitted to the sample `data`; `kernelFit data y` is the kernel fitted at the training point $y$,
nonnegative, integrable on $(0, 1)$ and of total mass $1$ there. These rules do not prescribe a
Beta estimator, kernel family, or bandwidth-selection rule. -/
structure FittingRules where
  betaFit : List unitInterval → BetaShapes
  kernelFit : List unitInterval → unitInterval → ℝ → ℝ
  kernel_nonneg : ∀ data y x, 0 ≤ kernelFit data y x
  kernel_integrable : ∀ data y, IntegrableOn (kernelFit data y) (Set.Ioo 0 1)
  kernel_mass : ∀ data y, ∫ x in Set.Ioo (0 : ℝ) 1, kernelFit data y x = 1

/-- The Beta component fitted to the simulated genome-wide fractions. Mathlib chooses zero at
both endpoints; on $(0, 1)$ this is the Gamma-normalized density of Eq. (2) of Wong et al.
2025. -/
noncomputable def totalComponent {C : ℕ} (fit : FittingRules)
    (samples : List (IBDFeatures C)) (x : unitInterval) : ℝ :=
  let shapes := fit.betaFit (samples.map IBDFeatures.total)
  betaPDFReal shapes.alpha shapes.beta (x : ℝ)

/-- Simulated longest-segment fractions on chromosome $i$ that lie strictly between $0$ and $1$. -/
noncomputable def interiorSamples {C : ℕ} (samples : List (IBDFeatures C))
    (i : Fin C) : List unitInterval :=
  (samples.map (fun s => s.longest i)).filter
    (fun y => decide (0 < (y : ℝ) ∧ (y : ℝ) < 1))

/-- Empirical mass on chromosome $i$ of an endpoint $x = 0$ or $x = 1$. -/
noncomputable def endpointMass {C : ℕ} (samples : List (IBDFeatures C))
    (i : Fin C) (x : ℝ) : ℝ :=
  (samples.countP (fun s => decide ((s.longest i : ℝ) = x)) : ℝ) / samples.length

/-- Conditional interior KDE, averaging the fitted kernels over the interior observations.
An empty interior sample gives zero by real division. -/
noncomputable def interiorKDE (fit : FittingRules) (data : List unitInterval) (x : ℝ) : ℝ :=
  (data.map (fun y => fit.kernelFit data y x)).sum / data.length

/-- Longest-segment likelihood relative to $\delta_0 + \delta_1 + \lambda$, where $\lambda$ is
Lebesgue measure restricted to $(0, 1)$: endpoint masses at zero and one, and the interior KDE
weighted by the empirical interior fraction. Eq. (3) of Wong et al. 2025 prints
$f_{\mathrm{kde}}(x)$ on $(0, 1)$. -/
noncomputable def longestComponent {C : ℕ} (fit : FittingRules)
    (samples : List (IBDFeatures C)) (i : Fin C) (x : unitInterval) : ℝ :=
  if (x : ℝ) = 0 then endpointMass samples i 0
  else if (x : ℝ) = 1 then endpointMass samples i 1
  else
    let data := interiorSamples samples i
    (data.length : ℝ) / samples.length * interiorKDE fit data (x : ℝ)

/-- The measure represented by `longestComponent`, with genuine endpoint atoms at $0$ and $1$. -/
noncomputable def longestLaw {C : ℕ} (fit : FittingRules)
    (samples : List (IBDFeatures C)) (i : Fin C) : Measure ℝ :=
  ENNReal.ofReal (endpointMass samples i 0) • Measure.dirac 0 +
    ENNReal.ofReal (endpointMass samples i 1) • Measure.dirac 1 +
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun x =>
      ENNReal.ofReal ((interiorSamples samples i).length / (samples.length : ℝ) *
        interiorKDE fit (interiorSamples samples i) x))

/-- Segment-count categories seen in the simulations; one further category pools all unseen
counts. Thus the number of categories is `seenCounts.card + 1`. -/
def seenCounts {C : ℕ} (samples : List (IBDFeatures C)) (i : Fin C) : Finset ℕ :=
  (samples.map (fun s => s.segments i)).toFinset

/-- The segment-count category of $x$ on chromosome $i$: $x$ itself when some simulation has $x$
segments there, and otherwise the single unseen-count category. -/
def countCategory {C : ℕ} (samples : List (IBDFeatures C)) (i : Fin C)
    (x : ℕ) : Option ℕ :=
  if x ∈ seenCounts samples i then some x else none

/-- Add-one smoothing: $(c_x + 1)/(N + d)$, where $c_x$ is the number of simulations whose segment
count on chromosome $i$ falls in the category of $x$, $N$ is `samples.length` and $d$ is
`seenCounts.card + 1`. The unseen category has no simulated observations. -/
noncomputable def countComponent {C : ℕ} (samples : List (IBDFeatures C))
    (i : Fin C) (x : ℕ) : ℝ :=
  ((samples.countP (fun s => decide
      (countCategory samples i (s.segments i) = countCategory samples i x)) : ℝ) + 1) /
    ((samples.length : ℝ) + ((seenCounts samples i).card : ℝ) + 1)

/-- Product pseudolikelihood of the three IBD feature families, as in Eq. (1) of Wong et al.
2025. -/
noncomputable def pseudolikelihood {C : ℕ} (fit : FittingRules)
    (samples : List (IBDFeatures C)) (observed : IBDFeatures C) : ℝ :=
  totalComponent fit samples observed.total *
    ∏ i : Fin C, longestComponent fit samples i (observed.longest i) *
      countComponent samples i (observed.segments i)

/-- **IBD pseudolikelihood classification of haploid parasite genealogical relationships.**
For each candidate relationship, use its supplied meiosis-simulation summaries to fit a Beta
component for total IBD, empirical endpoint spikes and an interior KDE for the longest segment
on each chromosome, and add-one-smoothed segment-count categories, including one unseen category.
The score is their product. Classify by any maximizing relationship, retaining all ties, and
compare hypothesis sets by the ratio of their maximum scores.

The interior KDE of the longest-segment component is weighted by the empirical interior
fraction; Eq. (3) of the source prints $f_{\mathrm{kde}}(x)$ on $(0, 1)$. Simulation generation and
the fitting rules are inputs, rather than a claimed fit or accuracy guarantee. Kernels are
nonnegative, integrable, and normalized on $(0, 1)$ so that the interior component has its stated
mixing mass. Chromosome and simulation counts are positive.
Candidate and hypothesis sets are finite and nonempty; the denominator maximum is positive. The
Beta component uses Mathlib's zero endpoint convention. No independence of the features is
required.

Source: W. Wong et al., "MalKinID: A classification model for identifying malaria parasite
genealogical relationships using identity-by-descent", Genetics 229 (2025), iyae197,
Methods Eqs. (1)–(5) and Results, https://doi.org/10.1093/genetics/iyae197. -/
public theorem_wanted ibd_pseudolikelihood_classification (C : ℕ) (hC : 0 < C)
    (G : Type*) [DecidableEq G] (fit : FittingRules)
    (simulations : G → List (IBDFeatures C)) (hSim : ∀ g, simulations g ≠ [])
    (observed : IBDFeatures C) (candidates Θ₀ Θ₁ : Finset G)
    (hCandidates : candidates.Nonempty) (hΘ₀ : Θ₀.Nonempty) (hΘ₁ : Θ₁.Nonempty)
    (hDen : 0 < Θ₁.sup' hΘ₁ (fun g => pseudolikelihood fit (simulations g) observed)) :
    ∃ (score : G → ℝ) (classified : Finset G) (ratio : ℝ),
      (∀ g, score g = pseudolikelihood fit (simulations g) observed) ∧
      (∀ g, g ∈ classified ↔ g ∈ candidates ∧ ∀ g' ∈ candidates, score g' ≤ score g) ∧
      classified.Nonempty ∧
      ratio = Θ₀.sup' hΘ₀ score / Θ₁.sup' hΘ₁ score

end WantedExt.Biology.IBDPseudolikelihoodWanted
