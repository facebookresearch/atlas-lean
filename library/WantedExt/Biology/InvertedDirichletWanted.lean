/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Haldane
public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace WantedExt.Biology.InvertedDirichletWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Topology

/-- The number of the first `n` events of the sequence `a` that fall at locus `i`, starting with no
immortal lineages. -/
def lineageCount {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) : ℕ :=
  ((Finset.range n).filter fun m => a m = i).card

/-- The probability that, in state `k`, the next event falls at locus `i`:
`(k i * s + Θ i * s) / ∑ j, (k j * s + Θ j * s)`, from splitting rate `s` and immigration rates
`Θ i * s`. These are the rates of the Yule establishment approximation. -/
noncomputable def eventProb {L : ℕ} (Θ : Fin (L + 1) → ℝ) (s : ℝ)
    (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)) : ℝ :=
  ((k i : ℝ) * s + Θ i * s) / ∑ j, ((k j : ℝ) * s + Θ j * s)

/-- The finite-history laws of the Yule event chain from the empty state: `A` is measurable and the
probability that the first `n` loci are `a 0, …, a (n - 1)` is
`∏ m < n, eventProb Θ s (lineageCount a m) (a m)`. `A ω n` is the locus receiving the next lineage.
The cylinder probabilities specify the process independently of its proposed limiting law. -/
def IsYuleEventProcess {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin (L + 1) → ℝ) (s : ℝ) (P : Measure Ω)
    (A : Ω → ℕ → Fin (L + 1)) : Prop :=
  Measurable A ∧ ∀ (n : ℕ) (a : ℕ → Fin (L + 1)),
    P {ω | ∀ m < n, A ω m = a m} =
      ∏ m ∈ Finset.range n, ENNReal.ofReal (eventProb Θ s (lineageCount a m) (a m))

/-- The joint vector of ratios to locus `0` (locus 1 in the source).
Division is totalized at zero; the limit statement asserts reference-count divergence. -/
noncomputable def lineageRatios {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) : Fin L → ℝ :=
  fun i => (lineageCount a n i.succ : ℝ) / (lineageCount a n 0 : ℝ)

/-- First event index at which the reference count reaches `m`.
The infimum returns zero if this count is never reached. -/
noncomputable def referenceHit {L : ℕ} (a : ℕ → Fin (L + 1)) (m : ℕ) : ℕ :=
  sInf {n : ℕ | m ≤ lineageCount a n 0}

/-- The joint law of the ratios `G (i + 1) / G 0` of independent `Gamma(Θ i, 1)` variables, with
shapes `Θ i` and common rate 1. -/
noncomputable def gammaRatioMeasure {L : ℕ} (Θ : Fin (L + 1) → ℝ) :
    Measure (Fin L → ℝ) :=
  Measure.map (fun g : Fin (L + 1) → ℝ => fun i : Fin L => g i.succ / g 0)
    (Measure.pi fun i => gammaMeasure (Θ i) 1)

/-- The proposed inverted Dirichlet density
`Γ(∑ Θ) / ∏ Γ(Θ i) · ∏ i, x i ^ (Θ (i + 1) - 1) · (1 + ∑ i, x i) ^ (-∑ i, Θ i)` on the positive
orthant, zero elsewhere. Its coefficient is `1 / B(Θ)`, where
`B(Θ) = (∏ i, Γ(Θ i)) / Γ(∑ i, Θ i)`. -/
noncomputable def invertedDirichletDensity {L : ℕ} (Θ : Fin (L + 1) → ℝ)
    (x : Fin L → ℝ) : ℝ≥0∞ :=
  if ∀ i, 0 < x i then
    ENNReal.ofReal (Real.Gamma (∑ i, Θ i) / (∏ i, Real.Gamma (Θ i)) *
      (∏ i, (x i) ^ (Θ i.succ - 1)) *
      (1 + ∑ i, x i) ^ (-(∑ i, Θ i)))
  else 0

/-- **Inverted Dirichlet limit of Yule lineage-count ratios and their preservation.** For finitely
many loci with positive mutation parameters `Θ i = 2 * Nₑ * μ i`, the Yule establishment
approximation, initialized with no immortal lineages, has joint ratio limit given by independent
gamma ratios and the displayed inverted Dirichlet density. The reference count tends to infinity
almost surely; convergence holds both by event number and at its successive reference-count hitting
times. The event chain and limit law are independent of positive selection strength. This is an
unbounded approximation, not a limit of counts in a fixed finite population.

The biological interpretation is a panmictic haploid population with forward
mutation only, complete redundancy of derived alleles and fitness `s_b * Z`.
Haldane's small-selection approximation is formalized by
`MathlibExt.Biology.PopulationGenetics.Haldane.tendsto_survivalProb_div`;
`MathlibExt.Biology.PopulationGenetics.Ewens.hoppeLaw` supplies the related
partition-valued urn background. Neither is assumed to provide a finite-colour
Dirichlet limit or an exact finite-selection establishment probability.

During the deterministic phase, the linkage-equilibrium ODE preserves the ratios
and their law on any closed observation interval where the reference frequency
is nonzero. The conclusion is conditional on this ODE, without an assertion
about arbitrary linkage.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation:
From sweeps to subtle frequency shifts", PLoS Genetics 15 (2019), e1008035,
Methods, Equations (1), (3)–(7), https://doi.org/10.1371/journal.pgen.1008035. -/
public theorem_wanted invertedDirichlet_limit_and_preservation
    {Ω : Type*} [MeasurableSpace Ω] (L : ℕ) (Nₑ : ℝ) (μ : Fin (L + 1) → ℝ)
    (hNₑ : 0 < Nₑ) (hμ : ∀ i, 0 < μ i) (s_b : ℝ) (hs_b : 0 < s_b)
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ℕ → Fin (L + 1))
    (hurn : IsYuleEventProcess (fun i => 2 * Nₑ * μ i) s_b P A) :
    let Θ : Fin (L + 1) → ℝ := fun i => 2 * Nₑ * μ i
    (∀ (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)),
      eventProb Θ s_b k i = ((k i : ℝ) + Θ i) / ∑ j, ((k j : ℝ) + Θ j)) ∧
    (∀ s : ℝ, 0 < s → IsYuleEventProcess Θ s P A) ∧
    IsProbabilityMeasure (gammaRatioMeasure Θ) ∧
    gammaRatioMeasure Θ = volume.withDensity (invertedDirichletDensity Θ) ∧
    ∃ R : Ω → Fin L → ℝ, Measurable R ∧ HasLaw R (gammaRatioMeasure Θ) P ∧
      (∀ᵐ ω ∂P,
        (∀ i, 0 < R ω i) ∧
        Tendsto (fun n => lineageCount (A ω) n 0) atTop atTop ∧
        (∀ m, lineageCount (A ω) (referenceHit (A ω) m) 0 = m) ∧
        Tendsto (lineageRatios (A ω)) atTop (𝓝 (R ω))) ∧
      TendstoInDistribution (fun n ω => lineageRatios (A ω) n) atTop R (fun _ => P) P ∧
      TendstoInDistribution (fun m ω => lineageRatios (A ω) (referenceHit (A ω) m))
        atTop R (fun _ => P) P ∧
      (∀ (a b : ℝ), a ≤ b →
        ∀ (p : ℝ → Ω → Fin (L + 1) → ℝ) (Zbar : ℝ → Ω → ℝ),
        (∀ t ∈ Icc a b, Measurable (p t)) →
        (∀ᵐ ω ∂P,
          (∀ i : Fin L, p a ω i.succ / p a ω 0 = R ω i) ∧
          ∀ t ∈ Icc a b, p t ω 0 ≠ 0 ∧
            ∀ i, HasDerivAt (fun u => p u ω i)
              (s_b * p t ω i * (1 - Zbar t ω)) t) →
        (∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ∀ i : Fin L,
          HasDerivAt (fun u => p u ω i.succ / p u ω 0) 0 t ∧
            p t ω i.succ / p t ω 0 = R ω i) ∧
        (∀ t ∈ Icc a b,
          HasLaw (fun ω => fun i : Fin L => p t ω i.succ / p t ω 0)
            (gammaRatioMeasure Θ) P))

/-- The folded beta-prime density of the allele-frequency ratio of the minor over the major locus,
at two loci with common population mutation rate `Θl`:
`2 * Γ (2 * Θl) / Γ Θl ^ 2 * x ^ (Θl - 1) * (1 + x) ^ (-(2 * Θl))` on `[0, 1]`, zero elsewhere.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to
subtle frequency shifts", PLoS Genetics 15 (2019), e1008035, Equation (9),
https://doi.org/10.1371/journal.pgen.1008035. -/
noncomputable def foldedBetaPrimeDensity (Θl x : ℝ) : ℝ≥0∞ :=
  if x ∈ Icc (0 : ℝ) 1 then
    ENNReal.ofReal (2 * Real.Gamma (2 * Θl) / Real.Gamma Θl ^ 2 *
      x ^ (Θl - 1) * (1 + x) ^ (-(2 * Θl)))
  else 0

/-- The background mutation rate `(L - 1) * Θl` of a trait with `L` loci of equal population
mutation rate `Θl`: the total population-scaled mutation rate at all loci other than the major
one.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to
subtle frequency shifts", PLoS Genetics 15 (2019), e1008035, Equation (10),
https://doi.org/10.1371/journal.pgen.1008035. -/
def backgroundMutationRate (L : ℕ) (Θl : ℝ) : ℝ := ((L : ℝ) - 1) * Θl

/-- `p` holds the derived-allele frequencies with ratios `x` to the reference locus `0` at adaptive
progress `f_w`: every frequency lies in `(0, 1)`, `p i.succ = x i * p 0`, and the remaining
frequency `∏ j, (1 - p j)` of the ancestral genotype is `f_w`.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to
subtle frequency shifts", PLoS Genetics 15 (2019), e1008035, Table 1 (the frequency ratios) and
the stopping condition `f_w = ∏ j, (1 - p j)` after Equation (8),
https://doi.org/10.1371/journal.pgen.1008035; the source gives this condition no name. -/
def IsFreqAtProgress {L : ℕ} (f_w : ℝ) (x : Fin L → ℝ) (p : Fin (L + 1) → ℝ) : Prop :=
  (∀ j, p j ∈ Ioo (0 : ℝ) 1) ∧ (∀ i : Fin L, p i.succ = x i * p 0) ∧ ∏ j, (1 - p j) = f_w

/-- Equation (8) of the source below without its delta factor, read at `f_w = ∏ j, (1 - p j)`:
`Γ (∑ i, Θ i) / (∏ i, Γ (Θ i)) * (∏ j, p j ^ (Θ j - 1)) * (∑ i, p i) ^ (-(∑ i, Θ i)) *
((∏ j, (1 - p j)) * ∑ j, p j / (1 - p j))` on the open unit cube, zero elsewhere. Its coefficient
is `1 / B[Θ]`, where `B[Θ] = (∏ i, Γ (Θ i)) / Γ (∑ i, Θ i)`.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to
subtle frequency shifts", PLoS Genetics 15 (2019), e1008035, Equation (8),
https://doi.org/10.1371/journal.pgen.1008035; the source states the law with its delta factor, at
a fixed `f_w`. -/
noncomputable def jointFreqDensity {n : ℕ} (Θ p : Fin n → ℝ) : ℝ≥0∞ :=
  if ∀ j, p j ∈ Ioo (0 : ℝ) 1 then
    ENNReal.ofReal (Real.Gamma (∑ i, Θ i) / (∏ i, Real.Gamma (Θ i)) *
      (∏ j, p j ^ (Θ j - 1)) * (∑ i, p i) ^ (-(∑ i, Θ i)) *
      ((∏ j, (1 - p j)) * ∑ j, p j / (1 - p j)))
  else 0

/-- **The background mutation rate decides sweeps versus shifts.** Work in the redundant
binary-trait model of `invertedDirichlet_limit_and_preservation`, with equal locus mutation rates
`Θ i = Θl = 2 * Nₑ * μ` at all loci and loci in linkage equilibrium.

At two loci, the ratio of the derived-allele frequency at the minor locus to the one at the major
locus is `min r r⁻¹` for the frequency ratio `r` of the second locus to the first, whose law is the
inverted Dirichlet law `gammaRatioMeasure`. Its law is the folded beta-prime law
`foldedBetaPrimeDensity Θl`, a probability density on `[0, 1]`; equivalently, the first locus is
the major one with probability `1 / 2` and conditioning `r` on that event gives the same law. No
selection coefficient, before or after the environmental change, enters any of these laws.

For `L ≥ 2` loci the background mutation rate is `backgroundMutationRate L Θl = (L - 1) * Θl`. The
mean of the folded beta-prime law at that rate tends to `0` as the rate tends to `0` and to `1` as
the rate tends to infinity. The source states the `L`-locus ratio law itself only as the
approximation that the two-locus law with `Θl` replaced by the background rate fits its
simulations; that approximation is not asserted here.

At adaptive progress `f_w ∈ (0, 1)`, measured by the remaining frequency of the ancestral genotype,
each ratio vector `x` of positive ratios comes from a unique frequency vector `F f_w x` in the open
unit cube, and the joint law of the derived-allele frequencies is the source's Equation (8):
`jointFreqDensity Θ` is a probability density, its ancestral genotype frequency `∏ j, (1 - p j)` is
uniform on `(0, 1)`, and its law is the integral over `f_w ∈ (0, 1)` of the law of `F f_w x` for
`x` distributed by the inverted Dirichlet law `gammaRatioMeasure Θ`. The ratios of `F f_w x` to
locus `0` are `x` at every `f_w`, and its largest frequency tends to `1` as `f_w` tends to `0`.
Equation (8) is stated for arbitrary positive
locus mutation rates, as the source gives it, and under linkage equilibrium; the source's appendix
extends the two-locus ratio law to arbitrary linkage, which is not asserted here.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to
subtle frequency shifts", PLoS Genetics 15 (2019), e1008035, Equations (8)-(10) and section
"Expected allele frequency ratio", https://doi.org/10.1371/journal.pgen.1008035. -/
public theorem_wanted backgroundMutationRate_decides_sweeps_versus_shifts
    (Nₑ μ : ℝ) (hNₑ : 0 < Nₑ) (hμ : 0 < μ) :
    let Θl : ℝ := 2 * Nₑ * μ
    let foldedLaw : ℝ → Measure ℝ := fun t => volume.withDensity (foldedBetaPrimeDensity t)
    let ratioLaw : Measure ℝ :=
      Measure.map (fun r : Fin 1 → ℝ => r 0) (gammaRatioMeasure (L := 1) fun _ => Θl)
    (IsProbabilityMeasure (foldedLaw Θl) ∧
      Measure.map (fun r : ℝ => min r r⁻¹) ratioLaw = foldedLaw Θl ∧
      ratioLaw (Iic 1) = 1 / 2 ∧
      (2 : ℝ≥0∞) • ratioLaw.restrict (Iic 1) = foldedLaw Θl) ∧
    (∀ L : ℕ, 2 ≤ L →
      Tendsto (fun t : ℝ => ∫ x, x ∂(foldedLaw (backgroundMutationRate L t)))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ => ∫ x, x ∂(foldedLaw (backgroundMutationRate L t)))
        atTop (𝓝 1)) ∧
    (∀ (L : ℕ) (Θ : Fin (L + 1) → ℝ), (∀ i, 0 < Θ i) →
      ∃ F : ℝ → (Fin L → ℝ) → Fin (L + 1) → ℝ, Measurable (Function.uncurry F) ∧
        (∀ f_w ∈ Ioo (0 : ℝ) 1, ∀ x : Fin L → ℝ, (∀ i, 0 < x i) →
          ∀ p : Fin (L + 1) → ℝ, IsFreqAtProgress f_w x p ↔ p = F f_w x) ∧
        IsProbabilityMeasure (volume.withDensity (jointFreqDensity Θ)) ∧
        Measure.map (fun p : Fin (L + 1) → ℝ => ∏ j, (1 - p j))
            (volume.withDensity (jointFreqDensity Θ)) = volume.restrict (Ioo (0 : ℝ) 1) ∧
        (∀ φ : (Fin (L + 1) → ℝ) → ℝ≥0∞, Measurable φ →
          ∫⁻ p, φ p ∂(volume.withDensity (jointFreqDensity Θ))
            = ∫⁻ f_w in Ioo (0 : ℝ) 1, ∫⁻ x, φ (F f_w x) ∂(gammaRatioMeasure Θ)) ∧
        ∀ x : Fin L → ℝ, (∀ i, 0 < x i) →
          Tendsto (fun f_w => ⨆ j, F f_w x j) (𝓝[>] 0) (𝓝 1))

end WantedExt.Biology.InvertedDirichletWanted
