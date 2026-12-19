/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import MathlibExt.Analysis.ScalarCalculus
import MathlibExt.Analysis.SpecialFunctions.Exp.ExpNeg
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Interval

/-!
# Recent effective size from the IBD-shared genome fraction

Two haplotypes share a segment identical by descent (IBD) at a site when their most recent common
ancestor there is recent. Following the Methods of Nait Saada et al. (2020), this file turns the
fraction of the genome covered by recent IBD segments into an aggregate recent effective population
size, and estimates the age of one segment from its length.

Time is in generations, and `N_e` is the time scale of the coalescent: one unit of coalescent time
is `N_e` generations. This `N_e` is the `2N = M` of `Kingman.lean`, the number of gene copies of a
diploid population of `N` individuals, so a pair of lineages coalesces after a time with mean `N_e`
generations, as in the source.

* **Coalescence before a threshold.** In a population of constant effective size `N_e`, the
  pairwise coalescence time at a site is exponential with mean `N_e`: it is `N_e T₂` for the
  holding time `T₂ ~ Exp(1)` of Kingman's coalescent of a pair (`hasLaw_mul_T_two`). For `T ≥ 0`,
  `P(t ≤ T) = 1 - e^{-T/N_e}` (`measureReal_mul_T_two_le`), the integral `∫₀ᵀ N_e⁻¹ e^{-s/N_e} ds`
  of its density, and `P(N T₂ ≤ T) ~ T / N` as `N → ∞` (`isEquivalent_measureReal_mul_T_two_le`).
* **Unbiasedness of the shared fraction.** Let `Γ` be a finite nonempty set of sites with
  coalescence times `t γ`, and `f_T = |Γ|⁻¹ ∑_{γ ∈ Γ} 1[t γ < T]` the IBD-shared fraction
  (`ibdSharedFraction`). Under a finite measure `μ` for which every `t γ` has the same law `ν`,
  `∫ f_T dμ = ν (-∞, T)` (`integral_ibdSharedFraction`), and `∫ f_T dμ = ν (-∞, T]` when `ν` has no
  atom at `T` (`integral_ibdSharedFraction_of_measure_singleton`), as for every exponential law
  (`integral_ibdSharedFraction_of_hasLaw_expMeasure_inv`). When `μ` is a probability measure, these
  say `E[f_T] = P(t < T)` and `E[f_T] = P(t ≤ T)`.
* **Estimator.** The mean `f̄_T` of `f_T` over a finite nonempty set of sampled pairs
  (`meanIBDSharedFraction`) satisfies the same identities (`integral_meanIBDSharedFraction`), and
  the aggregate recent effective size is `N̂_e = T / f̄_T` (`recentEffectiveSizeEstimate`), which
  solves `T / N̂_e = f̄_T` (`div_recentEffectiveSizeEstimate`). Inverting the exact constant-size
  probability instead gives `T / (1 - e^{-T/N_e}) ~ N_e`
  (`Real.isEquivalent_div_one_sub_exp_neg_div_atTop`).
* **Age of a segment from its length.** The source's model, which this file assumes and does not
  derive, is that the genetic length `l` (in Morgans) of a randomly chosen IBD segment whose most
  recent common ancestor lived `g > 0` generations ago is exponential with rate `2 g`. The
  likelihood of `g` at a length `l ≥ 0` is then the density `L(g) = 2 g e^{-2 l g}` of that law at
  `l` (`ibdSegmentAgeLikelihood`). Its derivative is `2 e^{-2 l g} (1 - 2 l g)`
  (`hasDerivAt_ibdSegmentAgeLikelihood`), and for `l > 0` it has the unique maximiser
  `ĝ = 1 / (2 l)` (`ibdSegmentAgeLikelihood_le`, `ibdSegmentAgeLikelihood_eq_iff`). These results
  are about the function `L`; how segments are sampled is not modelled.

The source writes `1[t_γ < T]` in `f_T` and `P(t ≤ T)` for its mean; the two agree exactly when the
common law of the coalescence times has no atom at `T`, which the statements here make explicit.

## Main results

* `recentEffectiveSize_ibdSharedFraction`: all of the above, for the pairwise Kingman coalescent
  run in generations.

## References

* J. Nait Saada, G. Kalantzis, D. Shyr, F. Cooper, M. Robinson, A. Gusev and P. F. Palamara,
  *Identity-by-descent detection across 487,409 British samples reveals fine scale population
  structure and ultra-rare variant associations*, Nat. Commun. 11 (2020), 6130, Methods
  ("Estimating the age of an IBD segment" and "Effective population size estimate"),
  <https://doi.org/10.1038/s41467-020-19588-x>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD

universe u v w

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Coalescence before a threshold -/

/-- When one unit of coalescent time is `N > 0` generations, the pairwise coalescence time in
generations, `N T₂` for the holding time `T₂ ~ Exp(1)` of the Kingman coalescent `K` of a pair, is
exponential with mean `N`. -/
theorem hasLaw_mul_T_two (K : KingmanTimes μ 2) {N : ℝ} (hN : 0 < N) :
    HasLaw (fun ω => N * K.T 2 ω) (expMeasure N⁻¹) μ := by
  have h2 : HasLaw (K.T 2) (expMeasure 1) μ := by
    simpa using K.hasLaw 2 (by simp)
  have hmul : HasLaw (fun x : ℝ => N * x) (expMeasure N⁻¹) (expMeasure 1) := by
    have h := hasLaw_map (P := expMeasure 1) (X := fun x : ℝ => N * x) (by fun_prop)
    rwa [expMeasure, gammaMeasure_map_const_mul one_pos one_pos hN, one_div] at h
  exact hmul.comp h2

/-- **Coalescence before a threshold.** For the Kingman coalescent `K` of a pair run in
generations at constant effective size `N > 0`, the probability that the pair coalesces within
`T ≥ 0` generations is `1 - exp (-T / N)`. -/
theorem measureReal_mul_T_two_le (K : KingmanTimes μ 2) {N : ℝ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) : μ.real {ω | N * K.T 2 ω ≤ T} = 1 - Real.exp (-T / N) := by
  rw [measureReal_le_of_hasLaw_expMeasure (inv_pos.2 hN) (hasLaw_mul_T_two K hN) hT, neg_div,
    inv_mul_eq_div]

/-- For the Kingman coalescent of a pair run in generations at size `N`, the probability of
coalescence within `T ≥ 0` generations is asymptotically `T / N` as `N → ∞`. -/
theorem isEquivalent_measureReal_mul_T_two_le (K : KingmanTimes μ 2) {T : ℝ} (hT : 0 ≤ T) :
    (fun N : ℝ => μ.real {ω | N * K.T 2 ω ≤ T}) ~[atTop] fun N => T / N := by
  refine (Real.isEquivalent_one_sub_exp_neg_div_atTop T).congr_left ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (measureReal_mul_T_two_le K hN hT).symm

/-! ### The IBD-shared fraction and the estimator -/

/-- The **IBD-shared fraction** of a pair of haplotypes over a set `Γ` of sites: with `t γ` the
pairwise coalescence time at site `γ`, the proportion `|Γ|⁻¹ ∑_{γ ∈ Γ} 1[t γ < T]` of sites whose
coalescence time is below the threshold `T`. For empty `Γ` it is `0`. -/
def ibdSharedFraction {ι : Type*} (Γ : Finset ι) (t : ι → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  (#Γ : ℝ)⁻¹ * ∑ γ ∈ Γ, (Set.Iio T).indicator 1 (t γ ω)

/-- The mean `f̄_T = |S|⁻¹ ∑_{p ∈ S} f_T(p)` of the IBD-shared fraction over a set `S` of sampled
pairs, where `t p γ` is the coalescence time of pair `p` at site `γ`. For empty `S` it is `0`. -/
def meanIBDSharedFraction {κ ι : Type*} (pairs : Finset κ) (Γ : Finset ι) (t : κ → ι → Ω → ℝ)
    (T : ℝ) (ω : Ω) : ℝ :=
  (#pairs : ℝ)⁻¹ * ∑ p ∈ pairs, ibdSharedFraction Γ (t p) T ω

/-- The **aggregate recent effective size** over the last `T` generations, `N̂_e = T / f̄_T`, from
the mean IBD-shared fraction `f̄_T` of the sampled pairs. When no site is shared, `f̄_T = 0` and
Lean's convention `x / 0 = 0` gives `0`. -/
def recentEffectiveSizeEstimate {κ ι : Type*} (pairs : Finset κ) (Γ : Finset ι)
    (t : κ → ι → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  T / meanIBDSharedFraction pairs Γ t T ω

/-- The estimate inverts the approximation `P(t ≤ T) ≈ T / N` at the observed mean fraction: for
`T ≠ 0`, `T / N̂_e = f̄_T` (also when `f̄_T = 0`, by Lean's convention `x / 0 = 0`). -/
theorem div_recentEffectiveSizeEstimate {κ ι : Type*} (pairs : Finset κ) (Γ : Finset ι)
    (t : κ → ι → Ω → ℝ) {T : ℝ} (hT : T ≠ 0) (ω : Ω) :
    T / recentEffectiveSizeEstimate pairs Γ t T ω = meanIBDSharedFraction pairs Γ t T ω :=
  div_div_cancel₀ hT

/-- The indicator `1[t < T]` of one site has integral `ν (-∞, T)`. -/
private lemma integral_indicator_Iio_comp {X : Ω → ℝ} {ν : Measure ℝ} (hX : HasLaw X ν μ)
    (T : ℝ) : μ[fun ω => (Set.Iio T).indicator (1 : ℝ → ℝ) (X ω)] = ν.real (Set.Iio T) := by
  rw [show (fun ω => (Set.Iio T).indicator (1 : ℝ → ℝ) (X ω)) =
      (Set.Iio T).indicator 1 ∘ X from rfl,
    hX.integral_comp ((measurable_one.indicator measurableSet_Iio).aestronglyMeasurable),
    integral_indicator_one measurableSet_Iio]

private lemma integrable_indicator_Iio_comp [IsFiniteMeasure μ] {X : Ω → ℝ} {ν : Measure ℝ}
    (hX : HasLaw X ν μ) (T : ℝ) :
    Integrable (fun ω => (Set.Iio T).indicator (1 : ℝ → ℝ) (X ω)) μ := by
  have : IsFiniteMeasure ν := hX.isFiniteMeasure_iff.1 inferInstance
  exact hX.integrable_comp ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)

private lemma integrable_ibdSharedFraction [IsFiniteMeasure μ] {ι : Type*} {Γ : Finset ι}
    {t : ι → Ω → ℝ} {ν : Measure ℝ} (ht : ∀ γ ∈ Γ, HasLaw (t γ) ν μ) (T : ℝ) :
    Integrable (ibdSharedFraction Γ t T) μ :=
  (integrable_finsetSum _ fun γ hγ => integrable_indicator_Iio_comp (ht γ hγ) T).const_mul _

/-- **Unbiasedness of the shared fraction.** Let `μ` be a finite measure under which the
coalescence times `t γ` at the sites of a finite nonempty set `Γ` all have the same law `ν`. Then
the integral of the IBD-shared fraction is `ν (-∞, T)`. When `μ` is a probability measure, this
says that the shared fraction has mean `P(t < T)`. -/
theorem integral_ibdSharedFraction [IsFiniteMeasure μ] {ι : Type*} {Γ : Finset ι}
    (hΓ : Γ.Nonempty) {t : ι → Ω → ℝ} {ν : Measure ℝ} (ht : ∀ γ ∈ Γ, HasLaw (t γ) ν μ)
    (T : ℝ) : μ[ibdSharedFraction Γ t T] = ν.real (Set.Iio T) := by
  unfold ibdSharedFraction
  rw [integral_const_mul,
    integral_finsetSum _ fun γ hγ => integrable_indicator_Iio_comp (ht γ hγ) T,
    sum_congr rfl fun γ hγ => integral_indicator_Iio_comp (ht γ hγ) T, sum_const, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hΓ.card_pos.ne'), one_mul]

/-- **Unbiasedness of the shared fraction**, closed form. Let `μ` be a finite measure under which
the coalescence times `t γ` at the sites of a finite nonempty set `Γ` all have the same law `ν`,
and let `ν` have no atom at `T`. Then the integral of the IBD-shared fraction is `ν (-∞, T]`. When
`μ` is a probability measure, this says `E[f_T] = P(t ≤ T)`. -/
theorem integral_ibdSharedFraction_of_measure_singleton [IsFiniteMeasure μ] {ι : Type*}
    {Γ : Finset ι} (hΓ : Γ.Nonempty) {t : ι → Ω → ℝ} {ν : Measure ℝ}
    (ht : ∀ γ ∈ Γ, HasLaw (t γ) ν μ) {T : ℝ} (hT : ν {T} = 0) :
    μ[ibdSharedFraction Γ t T] = ν.real (Set.Iic T) := by
  rw [integral_ibdSharedFraction hΓ ht, measureReal_congr (Iio_ae_eq_Iic' hT)]

/-- **Constant size.** Let `μ` be a finite measure under which the coalescence time at every site
of a finite nonempty set `Γ` is exponential with mean `N > 0`. Then the integral of the IBD-shared
fraction is `1 - exp (-T / N)` for `T ≥ 0`. This is its mean, as `μ` is a probability measure: its
image under the coalescence time at any site is the exponential law, a probability measure. -/
theorem integral_ibdSharedFraction_of_hasLaw_expMeasure_inv [IsFiniteMeasure μ] {ι : Type*}
    {Γ : Finset ι} (hΓ : Γ.Nonempty) {t : ι → Ω → ℝ} {N : ℝ} (hN : 0 < N)
    (ht : ∀ γ ∈ Γ, HasLaw (t γ) (expMeasure N⁻¹) μ) {T : ℝ} (hT : 0 ≤ T) :
    μ[ibdSharedFraction Γ t T] = 1 - Real.exp (-T / N) := by
  obtain ⟨γ, hγ⟩ := hΓ
  have hsing : expMeasure N⁻¹ {T} = 0 :=
    withDensity_absolutelyContinuous _ _ (Real.volume_singleton (a := T))
  rw [integral_ibdSharedFraction_of_measure_singleton ⟨γ, hγ⟩ ht hsing, neg_div, ← inv_mul_eq_div,
    ← measureReal_le_of_hasLaw_expMeasure (inv_pos.2 hN) (ht γ hγ) hT,
    (ht γ hγ).measureReal_eq (p := fun x => x ≤ T) measurableSet_Iic]
  rfl

/-- Let `μ` be a finite measure, and let the coalescence times `t p γ` have the same law `ν` under
`μ` for every pair `p` of a finite nonempty set of sampled pairs and every site `γ` of a finite
nonempty set `Γ`. Then the integral of the mean IBD-shared fraction over the pairs is `ν (-∞, T)`.
When `μ` is a probability measure, this says that it has mean `P(t < T)`. -/
theorem integral_meanIBDSharedFraction [IsFiniteMeasure μ] {κ ι : Type*} {pairs : Finset κ}
    (hpairs : pairs.Nonempty) {Γ : Finset ι} (hΓ : Γ.Nonempty) {t : κ → ι → Ω → ℝ}
    {ν : Measure ℝ} (ht : ∀ p ∈ pairs, ∀ γ ∈ Γ, HasLaw (t p γ) ν μ) (T : ℝ) :
    μ[meanIBDSharedFraction pairs Γ t T] = ν.real (Set.Iio T) := by
  unfold meanIBDSharedFraction
  rw [integral_const_mul,
    integral_finsetSum _ fun p hp => integrable_ibdSharedFraction (ht p hp) T,
    sum_congr rfl fun p hp => integral_ibdSharedFraction hΓ (ht p hp) T, sum_const,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hpairs.card_pos.ne'),
    one_mul]

/-- Let `μ` be a finite measure, and let the coalescence times `t p γ` have the same law `ν` under
`μ` for every pair `p` of a finite nonempty set of sampled pairs and every site `γ` of a finite
nonempty set `Γ`, with no atom at `T`. Then the integral of the mean IBD-shared fraction over the
pairs is `ν (-∞, T]`. When `μ` is a probability measure, this says that it has mean `P(t ≤ T)`. -/
theorem integral_meanIBDSharedFraction_of_measure_singleton [IsFiniteMeasure μ] {κ ι : Type*}
    {pairs : Finset κ} (hpairs : pairs.Nonempty) {Γ : Finset ι} (hΓ : Γ.Nonempty)
    {t : κ → ι → Ω → ℝ} {ν : Measure ℝ} (ht : ∀ p ∈ pairs, ∀ γ ∈ Γ, HasLaw (t p γ) ν μ)
    {T : ℝ} (hT : ν {T} = 0) :
    μ[meanIBDSharedFraction pairs Γ t T] = ν.real (Set.Iic T) := by
  rw [integral_meanIBDSharedFraction hpairs hΓ ht, measureReal_congr (Iio_ae_eq_Iic' hT)]

/-! ### Age of a segment from its length -/

/-- The **likelihood of the age** `g` (in generations) of an IBD segment of genetic length `l` (in
Morgans), `L(g) = 2 g exp (-2 l g)`. In the source's model, which is assumed here and not derived,
the length of a randomly chosen IBD segment whose most recent common ancestor lived `g > 0`
generations ago is exponential with rate `2 g`; for `l ≥ 0`, `L(g)` is the density of that law at
`l` (`ibdSegmentAgeLikelihood_eq_exponentialPDFReal`). -/
def ibdSegmentAgeLikelihood (l g : ℝ) : ℝ := 2 * g * Real.exp (-(2 * l * g))

/-- For `l ≥ 0`, the likelihood `ibdSegmentAgeLikelihood l g` is Mathlib's exponential density
formula `exponentialPDFReal (2 * g) l`; for `g > 0` this is the density at `l` of the exponential
law with rate `2 g`. -/
theorem ibdSegmentAgeLikelihood_eq_exponentialPDFReal {l : ℝ} (hl : 0 ≤ l) (g : ℝ) :
    ibdSegmentAgeLikelihood l g = exponentialPDFReal (2 * g) l := by
  simp only [ibdSegmentAgeLikelihood, exponentialPDFReal, gammaPDFReal, ite_eq_left hl,
    Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  ring_nf

/-- The derivative of the likelihood of the age of a segment of length `l`:
`L'(g) = 2 exp (-2 l g) (1 - 2 l g)`. -/
theorem hasDerivAt_ibdSegmentAgeLikelihood (l g : ℝ) :
    HasDerivAt (ibdSegmentAgeLikelihood l) (2 * Real.exp (-(2 * l * g)) * (1 - 2 * l * g)) g := by
  have h1 : HasDerivAt (fun g : ℝ => 2 * g) 2 g := by
    simpa using (hasDerivAt_id g).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun g : ℝ => Real.exp (-(2 * l * g)))
      (Real.exp (-(2 * l * g)) * -(2 * l)) g := by
    simpa using ((hasDerivAt_id g).const_mul (2 * l)).neg.exp
  change HasDerivAt (fun g => 2 * g * Real.exp (-(2 * l * g))) _ g
  convert h1.mul h2 using 1
  ring

/-- The likelihood in terms of `x = 2 l g`: `L(g) = l⁻¹ (x exp (-x))`. -/
private lemma ibdSegmentAgeLikelihood_eq_inv_mul {l : ℝ} (hl : 0 < l) (g : ℝ) :
    ibdSegmentAgeLikelihood l g = l⁻¹ * (2 * l * g * Real.exp (-(2 * l * g))) := by
  unfold ibdSegmentAgeLikelihood
  field_simp

/-- The value of the likelihood at `ĝ = 1 / (2 l)`. -/
private lemma ibdSegmentAgeLikelihood_inv_two_mul {l : ℝ} (hl : 0 < l) :
    ibdSegmentAgeLikelihood l (2 * l)⁻¹ = l⁻¹ * Real.exp (-1) := by
  rw [ibdSegmentAgeLikelihood_eq_inv_mul hl, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Maximum-likelihood age of a segment.** For a segment of length `l > 0`, the likelihood
of its age is largest at `ĝ = 1 / (2 l)`. -/
theorem ibdSegmentAgeLikelihood_le {l : ℝ} (hl : 0 < l) (g : ℝ) :
    ibdSegmentAgeLikelihood l g ≤ ibdSegmentAgeLikelihood l (2 * l)⁻¹ := by
  rw [ibdSegmentAgeLikelihood_eq_inv_mul hl, ibdSegmentAgeLikelihood_inv_two_mul hl]
  exact mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one _) (by positivity)

/-- **The maximum-likelihood age is unique.** For a segment of length `l > 0`, the likelihood of
its age `g` attains its maximum only at `g = 1 / (2 l)`. -/
theorem ibdSegmentAgeLikelihood_eq_iff {l : ℝ} (hl : 0 < l) {g : ℝ} :
    ibdSegmentAgeLikelihood l g = ibdSegmentAgeLikelihood l (2 * l)⁻¹ ↔ g = (2 * l)⁻¹ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hg
  have hx : 2 * l * g ≠ 1 := by
    intro hx
    exact hg (eq_inv_of_mul_eq_one_right hx)
  rw [ibdSegmentAgeLikelihood_eq_inv_mul hl, ibdSegmentAgeLikelihood_inv_two_mul hl] at h
  exact (mul_lt_mul_of_pos_left (Real.mul_exp_neg_lt_exp_neg_one hx) (inv_pos.2 hl)).ne h

/-! ### Main statement -/

/-- **Recent effective size from the IBD-shared genome fraction** (Nait Saada et al. 2020,
Methods). Let `K` be the Kingman coalescent of a pair under `μ` (which makes `μ` a probability
measure), run in generations at constant effective size `N_e > 0`, so that the coalescence time at
a site is `t = N_e T₂`, and let `T > 0`. Here `N_e` is the time scale for which one unit of
coalescent time is `N_e` generations: the `2N = M` of `Kingman.lean`.

* *Coalescence before a threshold:* `t` is exponential with mean `N_e`, and
  `P(t ≤ T) = ∫₀ᵀ N_e⁻¹ e^{-s/N_e} ds = 1 - e^{-T/N_e}`, which is asymptotically `T / N_e` as
  `N_e → ∞`.
* *Unbiasedness of the shared fraction:* in any model given by a finite measure `P` under which the
  coalescence times `t γ` at the sites of a finite nonempty set `Γ` all have the same law `ν`, the
  IBD-shared fraction `f_T = |Γ|⁻¹ ∑_{γ ∈ Γ} 1[t γ < T]` has integral `ν (-∞, T)`, and
  `ν (-∞, T]` when `ν` has no atom at `T`. When `P` is a probability measure, these say
  `E[f_T] = P(t < T)` and `E[f_T] = P(t ≤ T)`.
* *Estimator:* the same identities hold for the mean `f̄_T` of `f_T` over a finite nonempty set of
  sampled pairs, with `Γ` finite and nonempty; the estimate `N̂_e = T / f̄_T`
  (`recentEffectiveSizeEstimate`) satisfies `T / N̂_e = f̄_T`, inverting `P(t ≤ T) ≈ T / N_e` at
  the observed fraction; and inverting the exact constant-size probability instead gives
  `T / (1 - e^{-T/N}) ~ N` as `N → ∞`.
* *Age of a segment from its length:* the source models the length of a randomly chosen segment of
  age `g > 0` as exponential with rate `2 g`; this statement assumes that law and does not derive
  it. For a length `l ≥ 0`, the likelihood `L(g) = 2 g e^{-2 l g}` of the age `g` is Mathlib's
  exponential density formula `exponentialPDFReal (2 * g) l`, which for `g > 0` is the density at
  `l` of that law; its derivative is `L'(g) = 2 e^{-2 l g} (1 - 2 l g)`, and for `l > 0` it is
  maximal exactly at `ĝ = 1 / (2 l)`. These conclusions are about the function `L`; how segments
  are sampled is not modelled. -/
theorem recentEffectiveSize_ibdSharedFraction (K : KingmanTimes μ 2) {Ne T : ℝ} (hNe : 0 < Ne)
    (hT : 0 < T) :
    (HasLaw (fun ω => Ne * K.T 2 ω) (expMeasure Ne⁻¹) μ ∧
      μ.real {ω | Ne * K.T 2 ω ≤ T} = ∫ s in (0 : ℝ)..T, Ne⁻¹ * Real.exp (-s / Ne) ∧
      ∫ s in (0 : ℝ)..T, Ne⁻¹ * Real.exp (-s / Ne) = 1 - Real.exp (-T / Ne) ∧
      (fun N : ℝ => μ.real {ω | N * K.T 2 ω ≤ T}) ~[atTop] fun N => T / N) ∧
    (∀ {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω') [IsFiniteMeasure P] {ι : Type v}
      (Γ : Finset ι) (t : ι → Ω' → ℝ) (ν : Measure ℝ), Γ.Nonempty →
      (∀ γ ∈ Γ, HasLaw (t γ) ν P) →
      P[ibdSharedFraction Γ t T] = ν.real (Set.Iio T) ∧
        (ν {T} = 0 → P[ibdSharedFraction Γ t T] = ν.real (Set.Iic T))) ∧
    ((∀ {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω') [IsFiniteMeasure P] {κ : Type w}
      {ι : Type v} (pairs : Finset κ) (Γ : Finset ι) (t : κ → ι → Ω' → ℝ) (ν : Measure ℝ),
      pairs.Nonempty → Γ.Nonempty → (∀ p ∈ pairs, ∀ γ ∈ Γ, HasLaw (t p γ) ν P) →
      P[meanIBDSharedFraction pairs Γ t T] = ν.real (Set.Iio T) ∧
        (ν {T} = 0 → P[meanIBDSharedFraction pairs Γ t T] = ν.real (Set.Iic T))) ∧
      (∀ {Ω' : Type u} {κ : Type w} {ι : Type v} (pairs : Finset κ) (Γ : Finset ι)
        (t : κ → ι → Ω' → ℝ) (ω : Ω'),
        T / recentEffectiveSizeEstimate pairs Γ t T ω = meanIBDSharedFraction pairs Γ t T ω) ∧
      (fun N : ℝ => T / (1 - Real.exp (-T / N))) ~[atTop] fun N => N) ∧
    ((∀ l g : ℝ, 0 ≤ l → ibdSegmentAgeLikelihood l g = exponentialPDFReal (2 * g) l) ∧
      (∀ l g : ℝ, HasDerivAt (ibdSegmentAgeLikelihood l)
        (2 * Real.exp (-(2 * l * g)) * (1 - 2 * l * g)) g) ∧
      ∀ l : ℝ, 0 < l → ∀ g : ℝ,
        ibdSegmentAgeLikelihood l g ≤ ibdSegmentAgeLikelihood l (2 * l)⁻¹ ∧
          (ibdSegmentAgeLikelihood l g = ibdSegmentAgeLikelihood l (2 * l)⁻¹ ↔
            g = (2 * l)⁻¹)) := by
  have hint : ∫ s in (0 : ℝ)..T, Ne⁻¹ * Real.exp (-s / Ne) = 1 - Real.exp (-T / Ne) := by
    have h := ScalarCalculus.integral_expDecay (inv_pos.2 hNe) T
    simp_rw [intervalIntegral.integral_const_mul, neg_div, ← inv_mul_eq_div, ← neg_mul, h]
    field_simp
  refine ⟨⟨hasLaw_mul_T_two K hNe, (measureReal_mul_T_two_le K hNe hT.le).trans hint.symm, hint,
      isEquivalent_measureReal_mul_T_two_le K hT.le⟩,
    @fun _ _ P _ _ Γ t ν hΓ ht => ⟨integral_ibdSharedFraction hΓ ht T,
      fun h => integral_ibdSharedFraction_of_measure_singleton hΓ ht h⟩,
    ⟨@fun _ _ P _ _ _ pairs Γ t ν hpairs hΓ ht =>
      ⟨integral_meanIBDSharedFraction hpairs hΓ ht T,
        fun h => integral_meanIBDSharedFraction_of_measure_singleton hpairs hΓ ht h⟩,
      @fun _ _ _ pairs Γ t ω => div_recentEffectiveSizeEstimate pairs Γ t hT.ne' ω,
      Real.isEquivalent_div_one_sub_exp_neg_div_atTop hT.ne'⟩,
    fun l g hl => ibdSegmentAgeLikelihood_eq_exponentialPDFReal hl g,
    hasDerivAt_ibdSegmentAgeLikelihood,
    fun l hl g => ⟨ibdSegmentAgeLikelihood_le hl g, ibdSegmentAgeLikelihood_eq_iff hl⟩⟩

end Domains.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD
