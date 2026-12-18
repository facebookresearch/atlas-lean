/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RateShiftBirthDeath
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.RateShiftBirthDeathWanted

open MeasureTheory Set Filter
open scoped unitInterval Topology NNReal ENNReal

/-- Probability of no sampled descendant for a lineage that starts in a fresh regime drawn
from the shift distribution `ν`. -/
noncomputable def Φ {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (f : unitInterval) (t : ℝ) (η : ℝ≥0) : ℝ :=
  ∫ j, E ν birth death η f j t ∂ν

/-- The law of the divergence-age vector of an `n + 1`-tip sample with no shift on its
observed genealogy. This is a subprobability measure; empty samples are excluded. -/
noncomputable def observedLaw {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (i : Regime) (t : ℝ) (n : ℕ) :
    Measure (Fin n → ℝ) :=
  Measure.map (fun u k =>
    ((sampledGenealogy birth death η f i t u).getD (false, [])).2.getD k.val 0)
    ((noiseLaw ν).restrict {u | ∃ h : List ℝ, h.length = n ∧
      sampledGenealogy birth death η f i t u = some (true, h)})

/-- A continuous nonnegative likelihood density of `observedLaw`: the law of the sampled
genealogy on samples with no shift on the observed genealogy. For zero divergence ages
(`n = 0`) this is the probability of a single sampled tip with no shift on its lineage. For positive `n`
it is a density with respect to the node ages, rather than the probability of an exact
continuous-time tree. Continuity includes the boundary where a root age equals `t`. -/
def IsLikelihood {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (D : Regime → ℝ → List ℝ → ℝ) : Prop :=
  (∀ i n, ContinuousOn (fun p : ℝ × (Fin n → ℝ) => D i p.1 (List.ofFn p.2))
    {p | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1}) ∧
  (∀ i n t (x : Fin n → ℝ), 0 ≤ t → (∀ k, x k ∈ Icc 0 t) →
    0 ≤ D i t (List.ofFn x)) ∧
  (∀ i n t, 0 ≤ t → observedLaw ν birth death η f i t n =
    (volume.restrict {x : Fin n → ℝ | ∀ k, x k ∈ Ioo 0 t}).withDensity
      (fun x => ENNReal.ofReal (D i t (List.ofFn x))))

/-- **Backward equations for a birth–death process with regime shifts.** Rates are
nonnegative, fresh regimes have probability law `ν`, and present-day sampling is independent
with fraction `f`. `hfinite` expresses the nonexplosive, finite-horizon branching construction;
measurable rates and a continuous likelihood density specify the probabilistic meaning of
the source's observables. Regime space need not be finite, and neither rate must be positive.

Time is measured backward from the present. For any fixed observed planar descendant tree
with divergence ages `h`, `D i t h` is its likelihood with no shift on the observed genealogy.
Shifts in unsampled side branches are allowed and are integrated out through `E`. Its backward
equation holds above that tree's root, with a right derivative at the root. `E` is the
probability of no sampled descendant, and `Φ t η` averages it over a newly drawn regime.
At tips `E i 0 = 1 - f` and `D i 0 [] = f`. At an observed speciation of age `a`, the two
ordered daughter likelihoods multiply with the birth rate. With no shifts and complete
sampling, unequal birth and death rates give the stated negative-exponential extinction law.

Sources: D. L. Rabosky, J. S. Mitchell and J. Chang, "Is BAMM flawed? Theoretical and practical
concerns in the analysis of multi-rate diversification models", Systematic Biology (2017),
https://doi.org/10.1093/sysbio/syx037, section "Likelihoods of Rate-Shift Models", equations
(1)–(2); W. P. Maddison, P. E. Midford and S. P. Otto, "Estimating a binary
character's effect on speciation and extinction", Systematic Biology (2007). -/
public theorem_wanted backward_equations {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D) :
    (∀ i (h : List ℝ) (a t : ℝ), 0 ≤ a → (∀ s ∈ h, s ∈ Icc 0 a) → a ≤ t →
      HasDerivWithinAt (fun s => D i s h)
        (-((birth i : ℝ) + death i + η) * D i t h +
          2 * birth i * D i t h * E ν birth death η f i t) (Ici a) t) ∧
    (∀ i t, 0 ≤ t → HasDerivWithinAt (E ν birth death η f i)
      ((death i : ℝ) - ((birth i : ℝ) + death i + η) * E ν birth death η f i t +
        birth i * E ν birth death η f i t ^ 2 + η * Φ ν birth death f t η) (Ici 0) t) ∧
    (∀ i, E ν birth death η f i 0 = 1 - (f : ℝ) ∧ D i 0 [] = (f : ℝ)) ∧
    (∀ i a (l r : List ℝ), 0 ≤ a → (∀ s ∈ l, s ∈ Icc 0 a) →
      (∀ s ∈ r, s ∈ Icc 0 a) → D i a (l ++ [a] ++ r) = birth i * D i a l * D i a r) ∧
    (η = 0 → (f : ℝ) = 1 → ∀ i t, 0 ≤ t → birth i ≠ death i →
      E ν birth death η f i t =
        (death i : ℝ) * (1 - Real.exp (-(((birth i : ℝ) - death i) * t))) /
          ((birth i : ℝ) - death i * Real.exp (-(((birth i : ℝ) - death i) * t))))

end WantedExt.Biology.RateShiftBirthDeathWanted
