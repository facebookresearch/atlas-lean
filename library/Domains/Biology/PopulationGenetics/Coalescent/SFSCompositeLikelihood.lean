/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Mutation
public import Domains.Biology.PopulationGenetics.Coalescent.SFSFolded
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Simulation-based composite likelihood of the site frequency spectrum

Excoffier, Dupanloup, Huerta-Sánchez, Sousa and Foll, *Robust Demographic Inference from
Genomic and SNP Data* (2013), Methods, equations (1)–(4),
<https://doi.org/10.1371/journal.pgen.1003905>.
At fixed demographic parameters, `t k i` is the total length of branches on simulated tree `k`
compatible with segregating derived-count class `i`. For one population the classes are
`1, …, n-1`; for two they are segregating count pairs, including differences fixed between
populations but excluding the two globally monomorphic corners. Lengths are in generations
when the mutation rate is per site per generation. `Fin (z + 1)` indexes a nonempty batch.

The raw estimator pools lengths before dividing; it does not average tree-wise fractions or
apply the paper's numerical floor for unobserved classes. At nonnegative rate `μ` on a tree of
nonnegative length `T`, the Poisson no-mutation probability is `exp (-(μ * T))`. Averaging these
probabilities over equiprobable trees differs in general from using the mean length in the
exponential. When the pooled total length is positive, setting the monomorphic weight `q` to
the mean no-mutation probability gives each segregating weight a derivative at `μ = 0` equal
to its mean class length. This does not identify the working allocation with a finite-rate
mixture of class probabilities.

Under a genealogy law, `expectedFraction` is equation (1)'s class weight, the mean class length
divided by the mean total length, and `siteCountLaw` gives a site independent Poisson mutation
counts on the branches of each class, mixed over genealogies.

The cell weights and their product over observed counts are defined over the reals. For
nonnegative class lengths, positive pooled total length and `0 ≤ q ≤ 1`, the weights are cell
probabilities and the product is a composite likelihood up to a data-only coefficient. When
the pooled total is zero, every segregating weight is zero, so the weights sum to one exactly
when `q = 1`. The Poisson model gives `q = 1` when all trees have zero length. A composite
likelihood does not require linked sites to be independent.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood

/-- Sum of the real entries over a finite set of classes. For branch lengths partitioned by
segregating frequency class, this is the total tree length. -/
def treeLength {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ := ∑ i, t i

/-- Suppose that for each `2 ≤ k ≤ n` the epoch list `ps.getD (n - k) []` consists of `k`
positive block sizes summing to `n`. For any real epoch weights `T`, the sum of the unfolded
class lengths over `1 ≤ i < n` is the sum of `k * T k` over these epochs. This is the
`sum_sum_count_mul_eq_sum_mul` identity from `SFSFolded` written using `treeLength`. -/
theorem treeLength_sfsLength (n : ℕ) (ps : List (List ℕ)) (T : ℕ → ℝ)
    (hpos : ∀ k ∈ Icc 2 n, ∀ x ∈ ps.getD (n - k) [], 1 ≤ x)
    (hsum : ∀ k ∈ Icc 2 n, (ps.getD (n - k) []).sum = n)
    (hlen : ∀ k ∈ Icc 2 n, (ps.getD (n - k) []).length = k) :
    treeLength (fun i : ↥(Ico 1 n) => sfsLength n i ps T) = ∑ k ∈ Icc 2 n, (k : ℝ) * T k := by
  rw [treeLength, sum_coe_sort (Ico 1 n) (fun i => sfsLength n i ps T)]
  exact sum_sum_count_mul_eq_sum_mul ps T hpos hsum hlen

/-- Raw ratio in equation (2): sum the class-`i` entries across trees and divide by the pooled
total over all classes and trees. With nonnegative entries and positive pooled total this is
the fraction of branch length in class `i`. At zero pooled total the ratio is defined as zero. -/
def pooledFraction {ι : Type*} [Fintype ι] {z : ℕ} (t : Fin (z + 1) → ι → ℝ) (i : ι) : ℝ :=
  (∑ k, t k i) / ∑ k, treeLength (t k)

/-- For a nonempty finite batch of equally weighted trees, the pooled class-`i` ratio equals
the empirical mean class-`i` length divided by the empirical mean total tree length. -/
theorem pooledFraction_eq_ratio_of_means {ι : Type*} [Fintype ι] {z : ℕ}
    (t : Fin (z + 1) → ι → ℝ) (i : ι) :
    pooledFraction t i = (𝔼 k, t k i) / (𝔼 k, treeLength (t k)) := by
  simp only [pooledFraction, Fintype.expect_eq_sum_div_card]
  rw [div_div_div_cancel_right₀ (by positivity : (Fintype.card (Fin (z + 1)) : ℝ) ≠ 0)]

/-- Normalization consequence of equation (1): for finitely many `P`-integrable class lengths
with positive integral of their total, the ratios of the class integrals to the total integral
sum to one. This identity holds for any measure `P`. -/
theorem sum_expected_length_ratios {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (t : Ω → ι → ℝ) (ht : ∀ i, Integrable (fun ω => t ω i) P)
    (hT : 0 < ∫ ω, treeLength (t ω) ∂P) :
    (∑ i, (∫ ω, t ω i ∂P) / (∫ ω, treeLength (t ω) ∂P)) = 1 := by
  rw [← sum_div, ← integral_finsetSum univ (fun i _ => ht i)]
  exact div_self hT.ne'

/-- **Expected class weight.** For a genealogy law `P` and class lengths `t ω i`, the mean
class-`i` length divided by the mean total tree length,
`(∫ ω, t ω i ∂P) / ∫ ω, treeLength (t ω) ∂P`: for integrable class lengths with positive mean
total length, this is equation (1)'s $p_i = E(t_i) / E(T)$. If the total length has mean zero,
or is not integrable (so that its Bochner integral is zero), the ratio is zero by the convention
for division by zero.

Source: [L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, *Robust
Demographic Inference from Genomic and SNP Data* (Methods, Eq. (1), p. 10)][excoffier2013robust]. -/
def expectedFraction {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (t : Ω → ι → ℝ) (i : ι) : ℝ :=
  (∫ ω, t ω i ∂P) / ∫ ω, treeLength (t ω) ∂P

/-- The raw simulated fraction is nonnegative for nonnegative branch lengths. -/
theorem pooledFraction_nonneg {ι : Type*} [Fintype ι] {z : ℕ} {t : Fin (z + 1) → ι → ℝ}
    (ht : ∀ k i, 0 ≤ t k i) (i : ι) : 0 ≤ pooledFraction t i :=
  div_nonneg (sum_nonneg fun k _ => ht k i)
    (sum_nonneg fun k _ => sum_nonneg fun j _ => ht k j)

/-- With positive pooled length the raw simulated fractions sum to one. -/
theorem sum_pooledFraction {ι : Type*} [Fintype ι] {z : ℕ} (t : Fin (z + 1) → ι → ℝ)
    (hT : 0 < ∑ k, treeLength (t k)) : (∑ i, pooledFraction t i) = 1 := by
  simp only [pooledFraction, ← sum_div]
  rw [sum_comm]
  exact div_self hT.ne'

/-- If the pooled total length is zero, every pooled class ratio equals zero by the convention
for division by zero. -/
theorem pooledFraction_of_zero_length {ι : Type*} [Fintype ι] {z : ℕ}
    (t : Fin (z + 1) → ι → ℝ) (hT : ∑ k, treeLength (t k) = 0) (i : ι) :
    pooledFraction t i = 0 := by simp [pooledFraction, hT]

/-- For a genealogy with probability law `P`, measurable nonnegative total length `T` and
nonnegative rate `μ`, mixing the Poisson laws of mean `μ * T` gives zero-count probability
equal to the integral of `exp (-(μ * T))` under `P`. No finite mean of `T` is required. -/
theorem poissonMixture_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ℝ≥0) (T : Ω → ℝ≥0) (hT : Measurable T) :
    ((ProbabilityTheory.poissonMeasureKernel.comap (fun ω => μ * T ω)
      (measurable_const.mul hT)) ∘ₘ P).real {0} = ∫ ω, Real.exp (-(μ * (T ω : ℝ))) ∂P := by
  let K := ProbabilityTheory.poissonMeasureKernel.comap (fun ω => μ * T ω) (measurable_const.mul hT)
  have hs : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton _
  change (K ∘ₘ P).real {0} = _
  rw [measureReal_def, Measure.bind_apply hs K.aemeasurable,
    ← integral_toReal (K.measurable_coe hs).aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with ω
  change (K ω).real {0} = _
  simp [K, ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.poissonMeasureKernel_apply,
    ProbabilityTheory.poissonMeasure_real_singleton]

/-- **Class-resolved mutation counts of a site.** For a genealogy law `P`, measurable class
lengths `t ω i ≥ 0` and a mutation rate `μ ≥ 0` per unit branch length, the law of the count
vector `N : ι → ℕ` of one site, where `N i` is the number of its mutations on the branches of
class `i`: given the genealogy `ω` the counts are independent Poisson with means `μ * t ω i`
(`branchMutationKernel`, with each class taken as one branch class), and the law mixes them
over `P`. The vector `0` records a site with no mutation, and `Pi.single i 1` a site with
exactly one mutation, on a branch of class `i`.

Source: [L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, *Robust
Demographic Inference from Genomic and SNP Data* (Methods, "Composite likelihoods",
p. 10)][excoffier2013robust], which takes the mutations on the tree to be Poisson at rate `μ`;
the source does not resolve the counts by class. -/
def siteCountLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (t : Ω → ι → ℝ≥0) (ht : Measurable t) (μ : ℝ≥0) : Measure (ι → ℕ) :=
  MathlibExt.Biology.PopulationGenetics.Coalescent.branchMutationKernel μ t ht ∘ₘ P

/-- Uniform mean of `exp (-(μ * T k))` over a nonempty finite batch. For nonnegative `μ` and
nonnegative tree lengths `T k`, it is the empirical Poisson no-mutation probability. The real
formula also permits differentiation at zero. -/
def meanNoMutation {z : ℕ} (μ : ℝ) (T : Fin (z + 1) → ℝ) : ℝ :=
  𝔼 k, Real.exp (-(μ * T k))

/-- For a nonnegative rate `μ` and a nonempty finite batch of nonnegative tree lengths `T k`,
`meanNoMutation` equals the uniform mean of the zero-count probabilities of the Poisson laws
with means `μ * T k`. -/
theorem meanNoMutation_eq_mean_poisson_zero {z : ℕ} (μ : ℝ≥0) (T : Fin (z + 1) → ℝ≥0) :
    meanNoMutation μ (fun k => T k) =
      𝔼 k, (ProbabilityTheory.poissonMeasure (μ * T k)).real {0} := by
  simp [meanNoMutation, ProbabilityTheory.poissonMeasure_real_singleton]

/-- For a nonnegative rate and a nonempty finite batch of nonnegative tree lengths,
`meanNoMutation` is strictly positive and at most one. -/
theorem meanNoMutation_mem_Ioc {z : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {T : Fin (z + 1) → ℝ}
    (hT : ∀ k, 0 ≤ T k) : meanNoMutation μ T ∈ Set.Ioc 0 1 :=
  ⟨expect_pos (fun _ _ => Real.exp_pos _) univ_nonempty,
    expect_le univ_nonempty fun k _ =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ (hT k)))⟩

/-- For any real `μ` and nonempty finite batch of real lengths `T k`, the exponential of
`-(μ * mean length)` is at most the mean of `exp (-(μ * T k))` (Jensen's inequality). -/
theorem exp_mean_le_meanNoMutation {z : ℕ} (μ : ℝ) (T : Fin (z + 1) → ℝ) :
    Real.exp (-(μ * 𝔼 k, T k)) ≤ meanNoMutation μ T := by
  let w := (Fintype.card (Fin (z + 1)) : ℝ)⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  have hs : ∑ _k : Fin (z + 1), w = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, w]
    exact mul_inv_cancel₀ (by positivity)
  have h := convexOn_exp.map_sum_le (t := univ) (p := fun k => -(μ * T k))
    (fun _ _ => hw.le) hs (fun _ _ => Set.mem_univ _)
  simpa only [meanNoMutation, Fintype.expect_eq_sum_div_card, smul_eq_mul, ← mul_sum,
    sum_neg_distrib, div_eq_inv_mul, w, mul_neg, mul_left_comm _ μ] using h

/-- Real-valued cell weights: the monomorphic cell `none` has weight `q`; segregating cell
`some i` has weight `(1 - q) * pooledFraction t i`. Nonnegative class lengths, positive pooled
total length and `0 ≤ q ≤ 1` give a probability distribution on cells. At zero pooled total
length every segregating weight vanishes, so normalization then requires `q = 1`, as in the
Poisson no-mutation model for trees of zero length. -/
def cellMass {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ) (t : Fin (z + 1) → ι → ℝ) :
    Option ι → ℝ
  | none => q
  | some i => (1 - q) * pooledFraction t i

/-- If every class length is nonnegative and `0 ≤ q ≤ 1`, every cell weight is nonnegative,
including when the pooled total length is zero. -/
theorem cellMass_nonneg {ι : Type*} [Fintype ι] {z : ℕ} {t : Fin (z + 1) → ι → ℝ}
    (ht : ∀ k i, 0 ≤ t k i) {q : ℝ} (hq : q ∈ Set.Icc 0 1) (a : Option ι) :
    0 ≤ cellMass q t a := by
  cases a with
  | none => exact hq.1
  | some i => exact mul_nonneg (sub_nonneg.mpr hq.2) (pooledFraction_nonneg ht i)

/-- If the pooled total length is positive, the monomorphic and segregating weights sum to one
for any real `q`. The identity does not require the weights to be nonnegative. -/
theorem sum_cellMass {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ) (t : Fin (z + 1) → ι → ℝ)
    (hT : 0 < ∑ k, treeLength (t k)) : (∑ a, cellMass q t a) = 1 := by
  rw [Fintype.sum_option]
  simp only [cellMass, ← mul_sum, sum_pooledFraction t hT, mul_one, add_sub_cancel]

private theorem hasDerivAt_meanNoMutation_zero {z : ℕ} (T : Fin (z + 1) → ℝ) :
    HasDerivAt (fun μ => meanNoMutation μ T) (-(𝔼 k, T k)) 0 := by
  have h (k : Fin (z + 1)) :
      HasDerivAt (fun μ : ℝ => Real.exp (-(μ * T k))) (-T k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (T k)).neg.exp)
  simpa only [meanNoMutation, Fintype.expect_eq_sum_div_card, ← neg_div, sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := univ) (fun k _ => h k)).div_const (Fintype.card (Fin (z + 1)) : ℝ)

/-- If the pooled total length is positive and the monomorphic weight at rate `μ` is the mean
of `exp (-(μ * T k))` over the trees of total lengths `T k`, the derivative at `μ = 0` of the
working segregating weight for class `i` is the empirical mean of its lengths `t k i`. -/
theorem hasDerivAt_cellMass_zero {ι : Type*} [Fintype ι] {z : ℕ} (t : Fin (z + 1) → ι → ℝ)
    (hT : 0 < ∑ k, treeLength (t k)) (i : ι) :
    HasDerivAt (fun μ => cellMass (meanNoMutation μ (fun k => treeLength (t k))) t (some i))
      (𝔼 k, t k i) 0 := by
  have h := ((hasDerivAt_meanNoMutation_zero (fun k => treeLength (t k))).const_sub 1).mul_const
    (pooledFraction t i)
  convert h using 1
  · rfl
  · simp only [neg_neg, pooledFraction, Fintype.expect_eq_sum_div_card]
    field_simp [hT.ne']

/-- Product of real cell weights raised to their observed counts; `m none` directly records
the monomorphic count. For nonnegative class lengths, positive pooled total length and
`0 ≤ q ≤ 1`, this is a composite likelihood up to a count-only coefficient. At zero pooled
total length the segregating weights vanish and the cell weights are normalized only at
`q = 1`, the Poisson no-mutation value for trees of zero length. -/
def compositeLikelihood {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ) (t : Fin (z + 1) → ι → ℝ)
    (m : Option ι → ℕ) : ℝ := ∏ a, cellMass q t a ^ m a

/-- Algebraic factorization underlying equations (3)–(4): for real `q` and class entries,
the count product equals `q` to the monomorphic count times `1 - q` to the total segregating
count times the product of the pooled class ratios raised to their respective counts. The
identity is over any finite class set and does not require the weights to be probabilities. -/
theorem compositeLikelihood_factorization {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ)
    (t : Fin (z + 1) → ι → ℝ) (m : Option ι → ℕ) :
    compositeLikelihood q t m = q ^ m none * (1 - q) ^ (∑ i, m (some i)) *
      ∏ i, pooledFraction t i ^ m (some i) := by
  rw [compositeLikelihood, Fintype.prod_option]
  simp only [cellMass, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc]

end Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
