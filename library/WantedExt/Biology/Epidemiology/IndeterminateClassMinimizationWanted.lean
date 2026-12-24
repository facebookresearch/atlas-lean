/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Minimum-probability indeterminate class for a target accuracy

Measurements `r ∈ Ω` have density `P r` for positive and `N r` for negative samples with respect
to a reference measure `ν` on a standard Borel space (in the source, Lebesgue measure on a set of
measurements in `ℝᵈ`), both assigning zero mass to single points; with prevalence `p`, a test
sample has density `Q = p P + (1 - p) N` (`mixture`, Eq. (5)). A classification partitions `Ω`
into positive, negative and indeterminate measurable domains `D_P, D_N, D_h` up to sets that are
null for both `μ_P` and `μ_N` (`Classification`, Eqs. (2)–(4)), where `μ_P S = ∫_S P` and
`μ_N S = ∫_S N`. The error rate `E[D_P, D_N] = ∫_{D_P} (1 - p) N + ∫_{D_N} p P` (`errorRate`,
Eq. (6)) does not count indeterminates, and the accuracy restricted to the classified samples is
`L = 1 - E / ∫_D Q`, `D = D_P ∪ D_N` (`accuracy`, Eq. (7); `classifiedMass` is `∫_D Q`). The local
accuracy `Z(r, D_P, D_N)` of a binary classification is `p P / Q` on `D_P` and `(1 - p) N / Q` on
`D_N` (`localAccuracy`, Eq. (12)).

The hypothesis that `Ω` is standard Borel is what the source's use of Lebesgue measure provides:
the splitting of the level set `{Z⋆ = Z₀}` by `C` needs atomless densities on a standard Borel
space; on an arbitrary measurable space with null singletons the statement is false.

Source: P. N. Patrone, P. Bedekar, N. Pisanic, Y. C. Manabe, D. L. Thomas, C. D. Heaney and
A. J. Kearsley, "Optimal decision theory for diagnostic testing: minimizing indeterminate classes
with applications to saliva-based SARS-CoV-2 antibody assays", Mathematical Biosciences 351 (2022),
108858, Section 3, Eqs. (2)–(14) and Lemma 1 with its proof (Appendix),
<https://doi.org/10.1016/j.mbs.2022.108858>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.IndeterminateClassMinimizationWanted

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The measure `S ↦ ∫_S f` with density `f`: `μ_P = densityMeasure ν P` of Eq. (2a), the
probability that a positive sample falls in `S`, and `μ_N = densityMeasure ν N` of Eq. (2b).

Source: Patrone et al. (2022), Eqs. (2a)–(2b), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
noncomputable def densityMeasure (ν : Measure Ω) (P : Ω → ℝ) : Measure Ω :=
  ν.withDensity fun r => ENNReal.ofReal (P r)

/-- The density `Q = p P + (1 - p) N` of a test sample, for prevalence `p` and the densities `P` of
positive and `N` of negative samples.

Source: Patrone et al. (2022), Eq. (5), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
def mixture (p : ℝ) (P N : Ω → ℝ) (r : Ω) : ℝ := p * P r + (1 - p) * N r

open Classical in
/-- The local accuracy `Z(r, D_P, D_N)` of a binary classification: `p P (r) / Q (r)` on `D_P` and
`(1 - p) N (r) / Q (r)` on `D_N`. Conventions the source leaves open: the value is `0` outside
`D_P ∪ D_N`, `D_P` wins where the domains overlap, and a quotient by `Q (r) = 0` is `0`; these
points are null for the class measures.

Source: Patrone et al. (2022), Eq. (12), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
noncomputable def localAccuracy (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) (r : Ω) : ℝ :=
  if r ∈ DP then p * P r / mixture p P N r
  else if r ∈ DN then (1 - p) * N r / mixture p P N r else 0

/-- A classification of `Ω` into positive, negative and indeterminate measurable domains
(Eqs. (3)–(4)): the three domains cover `Ω` with `μ_P` and `μ_N` probability one, and any two of
them overlap in a set that is null for `μ_P` and `μ_N`.

Source: Patrone et al. (2022), Eqs. (3)–(4), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
structure Classification (ν : Measure Ω) (P N : Ω → ℝ) where
  /-- The positive domain `D_P`. -/
  pos : Set Ω
  /-- The negative domain `D_N`. -/
  neg : Set Ω
  /-- The indeterminate domain `D_h`. -/
  ind : Set Ω
  measurable_pos : MeasurableSet pos
  measurable_neg : MeasurableSet neg
  measurable_ind : MeasurableSet ind
  cover_P : densityMeasure ν P (pos ∪ neg ∪ ind) = 1
  cover_N : densityMeasure ν N (pos ∪ neg ∪ ind) = 1
  overlap_pos_neg : densityMeasure ν P (pos ∩ neg) = 0 ∧ densityMeasure ν N (pos ∩ neg) = 0
  overlap_pos_ind : densityMeasure ν P (pos ∩ ind) = 0 ∧ densityMeasure ν N (pos ∩ ind) = 0
  overlap_neg_ind : densityMeasure ν P (neg ∩ ind) = 0 ∧ densityMeasure ν N (neg ∩ ind) = 0

/-- The error rate `E[D_P, D_N] = ∫_{D_P} (1 - p) N + ∫_{D_N} p P` (Eq. (6)): the mass of negative
samples classified positive plus that of positive samples classified negative.

Source: Patrone et al. (2022), Eq. (6), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
noncomputable def errorRate (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  (∫ r in DP, (1 - p) * N r ∂ν) + ∫ r in DN, p * P r ∂ν

/-- The probability `∫_D Q = p μ_P(D) + (1 - p) μ_N(D)` that a test sample is classified, for the
classified domain `D = D_P ∪ D_N`, the denominator of Eq. (7) and the right side of the constraint
(11).

Source: Patrone et al. (2022), Eqs. (7) and (11), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
noncomputable def classifiedMass (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  ∫ r in DP ∪ DN, mixture p P N r ∂ν

/-- The accuracy `L = 1 - E_r` of the classified samples, where
`E_r = E / (p μ_P(D) + (1 - p) μ_N(D))` is the error conditioned on the classified samples
(Eq. (7)).

Source: Patrone et al. (2022), Eq. (7), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
noncomputable def accuracy (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (DP DN : Set Ω) : ℝ :=
  1 - errorRate ν p P N DP DN / classifiedMass ν p P N DP DN

/-- The classification `c` has classified samples of accuracy exactly `X`, the constraint
`p ∫_{D_P} P + (1 - p) ∫_{D_N} N = X ∫_D Q` of Eq. (11). The classified region is also required to
have positive probability, since otherwise the accuracy of the classified samples is undefined; the
source leaves this positivity implicit.

Source: Patrone et al. (2022), Eq. (11), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
def HasAccuracy (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (c : Classification ν P N) (X : ℝ) :
    Prop :=
  0 < classifiedMass ν p P N c.pos c.neg ∧
    p * (∫ r in c.pos, P r ∂ν) + (1 - p) * (∫ r in c.neg, N r ∂ν) =
      X * classifiedMass ν p P N c.pos c.neg

/-- The classified region `Ω ∖ ({Z⋆ < Z₀} ∪ C)`, for the local accuracy `Z = Z⋆` of the binary
optimum.

Source: Patrone et al. (2022), Eqs. (13a)–(14), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
def classifiedRegion (Z : Ω → ℝ) (Z₀ : ℝ) (C : Set Ω) : Set Ω :=
  ({r | Z r < Z₀} ∪ C)ᶜ

/-- The threshold equation (14) for `(Z₀, C)` and the target accuracy `X`, with the local accuracy
`Z = Z⋆` of the binary optimum: `C` is a measurable subset of the level set `{Z⋆ = Z₀}` and
`∫_D (Z⋆ - X) Q = 0` on the classified region `D`. The classified region is also required to have
positive probability; the source leaves this positivity implicit, although an empty classified
region also makes the integral vanish.

Source: Patrone et al. (2022), Eq. (14), <https://doi.org/10.1016/j.mbs.2022.108858>. -/
def IsThresholdSolution (ν : Measure Ω) (p : ℝ) (P N : Ω → ℝ) (Z : Ω → ℝ) (X Z₀ : ℝ)
    (C : Set Ω) : Prop :=
  MeasurableSet C ∧ C ⊆ {r | Z r = Z₀} ∧
    0 < ∫ r in classifiedRegion Z Z₀ C, mixture p P N r ∂ν ∧
    ∫ r in classifiedRegion Z Z₀ C, (Z r - X) * mixture p P N r ∂ν = 0

/-- **Minimum-probability indeterminate class for a target accuracy** (Patrone et al.).
Let `P, N` be nonnegative measurable probability densities with respect to a measure `ν` on a
standard Borel space, each assigning zero mass to every single point, and `p ∈ [0, 1]` the
prevalence. Let `(D_P⋆, D_N⋆)` be a measurable binary partition as in Eqs. (8)–(9):
`D_P⋆ = {p P > (1 - p) N} ∪ Ẑ_p` and `D_N⋆ = {(1 - p) N > p P} ∪ Ẑ_n`, where `Ẑ_p, Ẑ_n` split
the tie set `{p P = (1 - p) N}` arbitrarily. Put `Z⋆ = Z(·, D_P⋆, D_N⋆)`.

1. (Binary optimum; stated in the source and proved in its Ref. [5], P. N. Patrone and A. J.
   Kearsley, "Classification under uncertainty", Math. Med. Biol. (2021),
   <https://doi.org/10.1093/imammb/dqab007>, not in the paper) The error
   `E` among classifications with no indeterminate class (`μ_P` and `μ_N` null) is minimized by
   `(D_P⋆, D_N⋆)`.
2. Let `X` be a target accuracy with `L[D_P⋆, D_N⋆] < X`, and suppose `Z⋆ > X` on a set of
   positive probability for the test density `Q` (the page's "positive measure"). Then there are
   `Z₀` and `C` with `IsThresholdSolution`. For every such
   pair, the classification with `D_h = {Z⋆ < Z₀} ∪ C`, `D_P = D_P⋆ ∖ D_h` and
   `D_N = D_N⋆ ∖ D_h` has classified samples of accuracy exactly `X`, and among all
   classifications whose classified samples have accuracy exactly `X` it minimizes the
   probability `∫_{D_h} Q` of the indeterminate class (Eqs. (10), (13a)–(13c), (14)). Moreover
   `Z⋆ ≤ Z₀` on `D_h` and `Z⋆ ≥ Z₀` on the classified region, up to null sets.

Source: Patrone et al. (2022), Section 3, Eqs. (8)–(14) and Lemma 1 with its proof in the
Appendix, <https://doi.org/10.1016/j.mbs.2022.108858>. -/
theorem_wanted minimum_indeterminate_class_for_target_accuracy
    [StandardBorelSpace Ω] (ν : Measure Ω) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {P N : Ω → ℝ}
    (hPm : Measurable P) (hNm : Measurable N) (hP₀ : ∀ r, 0 ≤ P r) (hN₀ : ∀ r, 0 ≤ N r)
    (hPi : Integrable P ν) (hNi : Integrable N ν) (hP₁ : ∫ r, P r ∂ν = 1)
    (hN₁ : ∫ r, N r ∂ν = 1) (hPpt : ∀ a, ∫ r in {a}, P r ∂ν = 0)
    (hNpt : ∀ a, ∫ r in {a}, N r ∂ν = 0) {DPs DNs Zp Zn : Set Ω}
    (hDPs : MeasurableSet DPs) (hDNs : MeasurableSet DNs) (hZp : MeasurableSet Zp)
    (hZn : MeasurableSet Zn) (hZdis : Disjoint Zp Zn)
    (hZcov : Zp ∪ Zn = {r | p * P r = (1 - p) * N r})
    (hDPs' : DPs = {r | (1 - p) * N r < p * P r} ∪ Zp)
    (hDNs' : DNs = {r | p * P r < (1 - p) * N r} ∪ Zn) :
    (∀ c : Classification ν P N, densityMeasure ν P c.ind = 0 → densityMeasure ν N c.ind = 0 →
      errorRate ν p P N DPs DNs ≤ errorRate ν p P N c.pos c.neg) ∧
    ∀ X : ℝ, accuracy ν p P N DPs DNs < X →
      0 < densityMeasure ν (mixture p P N) {r | X < localAccuracy p P N DPs DNs r} →
      (∃ (Z₀ : ℝ) (C : Set Ω), IsThresholdSolution ν p P N (localAccuracy p P N DPs DNs) X Z₀ C) ∧
      ∀ (Z₀ : ℝ) (C : Set Ω),
        IsThresholdSolution ν p P N (localAccuracy p P N DPs DNs) X Z₀ C →
        ∃ c : Classification ν P N,
          c.ind = {r | localAccuracy p P N DPs DNs r < Z₀} ∪ C ∧ c.pos = DPs \ c.ind ∧
            c.neg = DNs \ c.ind ∧ HasAccuracy ν p P N c X ∧
            (∀ c' : Classification ν P N, HasAccuracy ν p P N c' X →
              ∫ r in c.ind, mixture p P N r ∂ν ≤ ∫ r in c'.ind, mixture p P N r ∂ν) ∧
            (∀ᵐ r ∂ν, r ∈ c.ind → localAccuracy p P N DPs DNs r ≤ Z₀) ∧
            (∀ᵐ r ∂ν, r ∈ classifiedRegion (localAccuracy p P N DPs DNs) Z₀ C →
              Z₀ ≤ localAccuracy p P N DPs DNs r)

end WantedExt.Biology.Epidemiology.IndeterminateClassMinimizationWanted
