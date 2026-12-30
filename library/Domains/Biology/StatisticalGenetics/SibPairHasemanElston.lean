/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.SibPairHasemanElstonWald
public import Domains.Biology.StatisticalGenetics.FullSibIBDVariance
public import Domains.Biology.StatisticalGenetics.GREML
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.BrownianQuadraticVariationMoments
import MathlibExt.Probability.FiniteProbability

/-!
# Sib-pair Haseman–Elston heritability from realized genome-wide IBD

Visscher et al. (2006) derive the sampling variance of the narrow-sense heritability estimated
from `n` full-sib pairs by the Haseman–Elston regression of the squared phenotype differences
on the realized genome-wide proportions of alleles that the pairs share identical by descent.
`sib_pair_haseman_elston` proves the least-squares slope and its mean `-2 a`, the heritability
estimate and its mean, the heritability working variance `2 (1 - t)² / (n v)` and the Wald
noncentrality, the single-locus specialization and the QTL equivalence, the variance of
genome-wide sharing under Haldane's model, and the cancellation of a shared family shift, which
Visscher et al. state or use. It also proves results derived here: the working slope variance
`8 p² (1 - t)² / (n v)`, the leading term of their slope variance; the exact conditional slope
variance under joint normality, with a relative error bound for the working approximation; the
variance of the linearized estimate; and the convergence of the empirical sharing variance.
Here `a` is the additive variance, `p` the phenotypic variance, `t` the sib correlation and
`v` the variance of the sharing.

The declarations keep the namespace `WantedExt.Biology.SibPairHasemanElstonWanted` of the
wanted statement that this module proves, so their full names, and the pages that link them,
are unchanged.

## References

* P. M. Visscher, S. E. Medland, M. A. R. Ferreira et al., *Assumption-free estimation of
  heritability from genome-wide identity-by-descent sharing between full siblings*, PLoS
  Genetics 2 (2006), e41, doi:10.1371/journal.pgen.0020041, Materials and Methods.
-/

@[expose] public section

namespace WantedExt.Biology.SibPairHasemanElstonWanted

open MeasureTheory ProbabilityTheory Filter Real
open Domains.Biology.StatisticalGenetics.FullSibIBD
open MathlibExt.Biology.StatisticalGenetics.GREML (heEstimate)

/-- The sample mean, with divisor equal to the number of observations. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- Sharing centered across the sampled full-sib pairs. -/
noncomputable def centered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - sampleMean x

/-- The empirical sharing variance, with divisor `n`, rather than `n - 1`. -/
noncomputable def sharingVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, centered x i ^ 2) / n

/-- A star matrix encoding scalar regression in `heEstimate`: only edges from vertex zero
carry centered predictors. Its synthetic vertices are not additional biological individuals. -/
noncomputable def regressionMatrix {n : ℕ} (x : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.cases (Fin.cases 0 (centered x) j) (fun _ => 0) i

/-- Regression with an intercept, encoded using the existing through-origin HE estimator.
The leading synthetic response is one, so its cross-products are the scalar responses. -/
noncomputable def slopeEstimate {n : ℕ} (x d : Fin n → ℝ) : ℝ :=
  heEstimate (regressionMatrix x) (Fin.cases 1 d)

/-- Squared phenotype differences within full-sib pairs. -/
def squaredDifferences {n : ℕ} (y : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  ((y i).1 - (y i).2) ^ 2

/-- The narrow-sense heritability estimate `-slopeEstimate x (squaredDifferences y) / (2 pHat)`:
minus the regression slope of the squared phenotype differences on the sharing, divided by twice
the supplied phenotypic variance estimate `pHat`. -/
noncomputable def heritabilityEstimate {n : ℕ} (x : Fin n → ℝ)
    (y : Fin n → ℝ × ℝ) (pHat : ℝ) : ℝ :=
  -slopeEstimate x (squaredDifferences y) / (2 * pHat)

/-- The residual variance used in the normal-phenotype working approximation: the variance
of a squared centered normal difference with variance `2 p (1 - t)`. -/
noncomputable def normalDifferenceSquareVariance (p t : ℝ) : ℝ :=
  Var[fun z : ℝ => z ^ 2; gaussianReal 0 (2 * p * (1 - t)).toNNReal]

/-- The homoscedastic working slope variance, computed from the normal squared-difference
variance and the predictor sum of squares `n v`. -/
noncomputable def workingSlopeVariance (n : ℕ) (p t v : ℝ) : ℝ :=
  normalDifferenceSquareVariance p t / (n * v)

/-- The slope contribution to the delta-method variance of heritability, freezing the
phenotypic variance denominator at its population value. -/
noncomputable def workingHeritabilityVariance (n : ℕ) (p t v : ℝ) : ℝ :=
  workingSlopeVariance n p t v / (4 * p ^ 2)

/-- First-order linearization of `-betaHat / (2 pHat)` at `(-2 a, p)`. -/
noncomputable def linearizedHeritability {n : ℕ} (x : Fin n → ℝ)
    (y : Fin n → ℝ × ℝ) (pHat p a : ℝ) : ℝ :=
  -slopeEstimate x (squaredDifferences y) / (2 * p) - a / p ^ 2 * (pHat - p)

section Proof

open scoped NNReal ENNReal

/-! ### Sums over the sampled pairs -/

private theorem sum_centered_sq_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, centered x i ^ 2 = n * sharingVariance x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [sharingVariance]
    field_simp

/-- A sum over the pairs `i < j` of `Fin (n + 1)` of a function that vanishes off the row `0`
is the sum over the row `0`. -/
private theorem sum_pairs_of_row_zero {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hF : ∀ i j, i ≠ 0 → F i j = 0) :
    ∑ p ∈ MathlibExt.Biology.StatisticalGenetics.GREML.pairs (n + 1), F p.1 p.2 =
      ∑ k : Fin n, F 0 k.succ := by
  rw [MathlibExt.Biology.StatisticalGenetics.GREML.pairs, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, ∑ j : Fin (n + 1),
      (if (i.succ, j).1 < (i.succ, j).2 then F (i.succ, j).1 (i.succ, j).2 else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hF _ _ (Fin.succ_ne_zero i)]
  simp only [hrest, Finset.sum_const_zero, add_zero, lt_self_iff_false, ite_false, zero_add,
    Fin.succ_pos, ite_true]

private theorem slopeEstimate_eq {n : ℕ} (x d : Fin n → ℝ) :
    slopeEstimate x d = (∑ i, centered x i * d i) / ∑ i, centered x i ^ 2 := by
  unfold slopeEstimate MathlibExt.Biology.StatisticalGenetics.GREML.heEstimate
  have hrow : ∀ i j : Fin (n + 1), i ≠ 0 → regressionMatrix x i j = 0 := by
    intro i j hi
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp [regressionMatrix]
  rw [sum_pairs_of_row_zero (fun i j => regressionMatrix x i j *
      ((Fin.cases 1 d : Fin (n + 1) → ℝ) i * (Fin.cases 1 d : Fin (n + 1) → ℝ) j))
      (fun i j hi => by simp [hrow i j hi]),
    sum_pairs_of_row_zero (fun i j => regressionMatrix x i j ^ 2)
      (fun i j hi => by simp [hrow i j hi])]
  simp [regressionMatrix]

/-! ### The least-squares line of `MathlibExt.Probability.FiniteProbability` -/

private theorem fpSampleMean_eq {n : ℕ} (x : Fin n → ℝ) :
    MathlibExt.Probability.FiniteProbability.sampleMean x = sampleMean x := by
  rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin,
    sampleMean]

private theorem sxy_self_eq_sum_centered_sq {n : ℕ} (x : Fin n → ℝ) :
    MathlibExt.Probability.FiniteProbability.sxy x x = ∑ i, centered x i ^ 2 := by
  rw [MathlibExt.Probability.FiniteProbability.sxy_self_eq]
  simp only [centered, fpSampleMean_eq]

private theorem slopeEstimate_eq_olsSlope {n : ℕ} (x d : Fin n → ℝ) :
    slopeEstimate x d = MathlibExt.Probability.FiniteProbability.olsSlope x d := by
  rw [slopeEstimate_eq, MathlibExt.Probability.FiniteProbability.olsSlope,
    MathlibExt.Probability.FiniteProbability.sxy_eq_sum_sub_mul, sxy_self_eq_sum_centered_sq]
  simp only [centered, fpSampleMean_eq]

/-- The least-squares fit with an intercept: the centered slope and the intercept
`d̄ - b x̄` minimize the residual sum of squares. -/
private theorem ols_le {n : ℕ} (x d : Fin n → ℝ) (α β : ℝ) :
    (∑ i, (d i - (sampleMean d - slopeEstimate x d * sampleMean x) -
        slopeEstimate x d * x i) ^ 2) ≤ ∑ i, (d i - α - β * x i) ^ 2 := by
  have h := MathlibExt.Probability.FiniteProbability.rssLine_ols_le x d α β
  simp only [MathlibExt.Probability.FiniteProbability.rssLine,
    MathlibExt.Probability.FiniteProbability.olsIntercept, fpSampleMean_eq,
    ← slopeEstimate_eq_olsSlope] at h
  convert h using 2 <;> ring

/-! ### Moments of squared Gaussian differences -/

/-- A real Gaussian random variable `D` with mean zero satisfies `Var[D²] = 2 Var[D]²`. -/
private theorem variance_sq_of_hasGaussianLaw {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
    {D : Γ → ℝ} (hD : HasGaussianLaw D ν) (h0 : ν[D] = 0) :
    Var[fun ω => D ω ^ 2; ν] = 2 * Var[D; ν] ^ 2 := by
  have hmap := hD.map_eq_gaussianReal
  rw [h0] at hmap
  have hmeas : AEMeasurable D ν := hD.aemeasurable
  have : Var[fun ω => D ω ^ 2; ν] = Var[fun z : ℝ => z ^ 2; ν.map D] := by
    rw [variance_map (by fun_prop) hmeas]; rfl
  rw [this, hmap, variance_fun_sq_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]

private theorem difference_moments {Γ : Type*} [mΓ : MeasurableSpace Γ] {ν : Measure Γ}
    [hν : IsFiniteMeasure ν] {U V : Γ → ℝ} {p t a x : ℝ}
    (hMem : MemLp U 2 ν ∧ MemLp V 2 ν) (hm : ν[U] = ν[V])
    (hv : Var[U; ν] = p ∧ Var[V; ν] = p) (hc : cov[U, V; ν] = p * t + a * (x - 1 / 2)) :
    ν[U - V] = 0 ∧ Var[U - V; ν] = 2 * (p * (1 - t) - a * (x - 1 / 2)) := by
  constructor
  · rw [integral_sub' (hMem.1.integrable one_le_two) (hMem.2.integrable one_le_two), hm, sub_self]
  · rw [variance_sub hMem.1 hMem.2, hv.1, hv.2, hc]
    ring

/-! ### The genome-wide IBD proportion -/

private theorem ibdProportion_mem_Icc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : ι → ℝ} (M : FullSibHaldaneModel μ l) (k : ι) (x : ℝ) (ω : Ω) :
    M.ibdProportion k x ω ∈ Set.Icc 0 1 := by
  unfold FullSibHaldaneModel.ibdProportion FullSibHaldaneModel.ibdPat
    FullSibHaldaneModel.ibdMat
  constructor <;> split_ifs <;> norm_num

private theorem chromosomeIBD_mem_Icc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : ι → ℝ} (M : FullSibHaldaneModel μ l) {k : ι} (hk : 0 < l k) (ω : Ω) :
    M.chromosomeIBD k ω ∈ Set.Icc 0 1 := by
  unfold FullSibHaldaneModel.chromosomeIBD
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..l k, M.ibdProportion k x ω :=
    intervalIntegral.integral_nonneg hk.le fun u _ => (ibdProportion_mem_Icc M k u ω).1
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l k)
    (f := fun x => M.ibdProportion k x ω) (C := 1) fun u _ => by
      have h := ibdProportion_mem_Icc M k u ω
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, sub_zero, abs_of_pos hk, one_mul] at hle
  exact ⟨div_nonneg hnn hk.le, (div_le_one hk).2 hle⟩

private theorem genomeIBD_mem_Icc {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} {l : ι → ℝ} (M : FullSibHaldaneModel μ l) (hl : ∀ k, 0 < l k) (ω : Ω) :
    M.genomeIBD ω ∈ Set.Icc 0 1 := by
  unfold FullSibHaldaneModel.genomeIBD
  have hL : 0 < ∑ k, l k := Finset.sum_pos (fun k _ => hl k) Finset.univ_nonempty
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (hl k).le (chromosomeIBD_mem_Icc M (hl k) ω).1) hL.le, (div_le_one hL).2 ?_⟩
  exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hl k).le
    (chromosomeIBD_mem_Icc M (hl k) ω).2

private theorem measurable_genomeIBD {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {l : ι → ℝ} (M : FullSibHaldaneModel μ l) : Measurable M.genomeIBD := by
  have hπ : ∀ k, Measurable (fun p : Ω × ℝ => M.ibdProportion k p.2 p.1) := fun k =>
    (Measurable.of_discrete (f := fun v :
      WantedExt.Biology.StatisticalGenetics.LanderGreenWanted.InheritanceVector 4 =>
        (((if v 0 = v 1 then 1 else 0) + (if v 2 = v 3 then 1 else 0)) / 2 : ℝ))).comp
      ((M.measurable_vec k).comp (measurable_snd.prodMk measurable_fst))
  have hchrom : ∀ k, Measurable (M.chromosomeIBD k) := by
    intro k
    unfold FullSibHaldaneModel.chromosomeIBD
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact (((hπ k).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.uIoc 0 (l k)))).const_smul
        (if (0 : ℝ) ≤ l k then 1 else -1 : ℝ)).measurable.div_const _
  unfold FullSibHaldaneModel.genomeIBD
  exact (Finset.measurable_sum _ fun k _ => (hchrom k).const_mul _).div_const _

/-! ### The weak law for the empirical sharing variance -/

private theorem sharingVariance_eq {m : ℕ} (x : ℕ → ℝ) :
    sharingVariance (fun i : Fin m => x i) =
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, x i ^ 2 - ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, x i) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sharingVariance]
  · simp only [sharingVariance, centered, ← fpSampleMean_eq]
    rw [MathlibExt.Probability.FiniteProbability.sum_sq_sub_sampleMean, Fintype.card_fin,
      fpSampleMean_eq, sampleMean, Fin.sum_univ_eq_sum_range (fun i => x i ^ 2),
      Fin.sum_univ_eq_sum_range x]
    field_simp

private theorem tendstoInMeasure_sharingVariance {Γ : Type*} [MeasurableSpace Γ]
    {ν : Measure Γ} [IsProbabilityMeasure ν] {ρ : Measure ℝ} (X : ℕ → Γ → ℝ)
    (hind : iIndepFun X ν) (hlaw : ∀ i, HasLaw (X i) ρ ν) (hρ : MemLp id 2 ρ) :
    TendstoInMeasure ν (fun m ω => sharingVariance (fun i : Fin m => X i ω)) atTop
      (fun _ => Var[id; ρ]) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) ν ν := fun i =>
    (hlaw i).identDistrib (hlaw 0)
  have hpair : Pairwise (fun i j => X i ⟂ᵢ[ν] X j) := fun i j hij => hind.indepFun hij
  have hmem := (hlaw 0).memLp hρ
  have hsq : Measurable (fun z : ℝ => z ^ 2) := measurable_id.pow_const 2
  have hlaw1 := strong_law_ae X (hmem.integrable one_le_two) hpair hident
  have hlaw2 := strong_law_ae (fun i ω => X i ω ^ 2) hmem.integrable_sq
    (fun i j hij => (hpair hij).comp hsq hsq) (fun i => (hident i).comp hsq)
  have hvar : ν[fun ω => X 0 ω ^ 2] - ν[X 0] ^ 2 = Var[id; ρ] := by
    rw [← (hlaw 0).variance_eq, variance_eq_sub hmem]
    rfl
  refine tendstoInMeasure_of_tendsto_ae (fun m => ?_) ?_
  · simp only [sharingVariance, centered, sampleMean]
    have : ∀ i, AEStronglyMeasurable (X i) ν := fun i => (hlaw i).aemeasurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [hlaw1, hlaw2] with ω hω1 hω2
    simp_rw [sharingVariance_eq (fun i => X i ω)]
    rw [← hvar]
    simp only [smul_eq_mul] at hω1 hω2
    exact hω2.sub (hω1.pow 2)

/-! ### The working variances -/

private theorem normalDifferenceSquareVariance_eq {p t : ℝ} (hp : 0 < p) (ht : t < 1) :
    normalDifferenceSquareVariance p t = 8 * p ^ 2 * (1 - t) ^ 2 := by
  unfold normalDifferenceSquareVariance
  have h : 0 ≤ 2 * p * (1 - t) := (mul_pos (mul_pos two_pos hp) (by linarith)).le
  rw [variance_fun_sq_gaussianReal, Real.coe_toNNReal _ h]
  ring

private theorem workingSlopeVariance_eq {n : ℕ} {p t : ℝ} (hp : 0 < p) (ht : t < 1) (w : ℝ) :
    workingSlopeVariance n p t w = 8 * p ^ 2 * (1 - t) ^ 2 / (n * w) := by
  simp only [workingSlopeVariance, normalDifferenceSquareVariance_eq hp ht]

private theorem workingHeritabilityVariance_eq {n : ℕ} {p t : ℝ} (hp : 0 < p) (ht : t < 1)
    (w : ℝ) : workingHeritabilityVariance n p t w = 2 * (1 - t) ^ 2 / (n * w) := by
  simp only [workingHeritabilityVariance, workingSlopeVariance_eq hp ht]
  rcases eq_or_ne ((n : ℝ) * w) 0 with hw | hw
  · simp [hw]
  · field_simp
    ring

private theorem working_wald {n : ℕ} {p t : ℝ} (hp : 0 < p) (ht : t < 1) (θ w : ℝ) :
    waldNoncentrality θ (workingHeritabilityVariance n p t w) =
      n / (2 * (1 - t) ^ 2) * (θ ^ 2 * w) := by
  rw [workingHeritabilityVariance_eq hp ht, waldNoncentrality, div_div_eq_mul_div]
  ring

private theorem heritability_eq_mul_slope {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℝ × ℝ) (p : ℝ) :
    heritabilityEstimate x y p = -(1 / (2 * p)) * slopeEstimate x (squaredDifferences y) := by
  rw [heritabilityEstimate]
  ring

private theorem slopeEstimate_eq_sum {n : ℕ} (x d : Fin n → ℝ) :
    slopeEstimate x d = ∑ i, centered x i / (∑ j, centered x j ^ 2) * d i := by
  rw [slopeEstimate_eq, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Means -/

private theorem integral_squaredDifferences_slope {Γ : Type*} [MeasurableSpace Γ]
    {ν : Measure Γ} [IsProbabilityMeasure ν] {n : ℕ} (x : Fin n → ℝ) (Y : Fin n → Γ → ℝ × ℝ)
    (p a t : ℝ)
    (hMem : ∀ i, MemLp (fun ω => (Y i ω).1) 2 ν ∧ MemLp (fun ω => (Y i ω).2) 2 ν)
    (hMeans : ∀ i, ν[fun ω => (Y i ω).1] = ν[fun ω => (Y i ω).2])
    (hVariance : ∀ i, Var[fun ω => (Y i ω).1; ν] = p ∧ Var[fun ω => (Y i ω).2; ν] = p)
    (hAdditive : ∀ i, cov[fun ω => (Y i ω).1, fun ω => (Y i ω).2; ν] =
      p * t + a * (x i - 1 / 2))
    (hS : 0 < ∑ i, centered x i ^ 2) :
    (∀ i, ν[fun ω => squaredDifferences (fun i => Y i ω) i] =
      2 * p * (1 - t) + a - 2 * a * x i) ∧
    ν[fun ω => slopeEstimate x (squaredDifferences (fun i => Y i ω))] = -2 * a := by
  have hdint : ∀ i, Integrable (fun ω => squaredDifferences (fun i => Y i ω) i) ν := fun i =>
    ((hMem i).1.sub (hMem i).2).integrable_sq
  have hEd : ∀ i, ν[fun ω => squaredDifferences (fun i => Y i ω) i] =
      2 * p * (1 - t) + a - 2 * a * x i := by
    intro i
    obtain ⟨h0, hv⟩ := difference_moments (hMem i) (hMeans i) (hVariance i) (hAdditive i)
    rw [variance_eq_integral ((hMem i).1.sub (hMem i).2).aemeasurable, h0] at hv
    simp only [Pi.sub_apply, sub_zero] at hv
    simp only [squaredDifferences]
    rw [hv]
    ring
  refine ⟨hEd, ?_⟩
  have hx : MathlibExt.Probability.FiniteProbability.sxy x x ≠ 0 := by
    rw [sxy_self_eq_sum_centered_sq]; exact hS.ne'
  simp_rw [slopeEstimate_eq_olsSlope]
  rw [MathlibExt.Probability.FiniteProbability.integral_olsSlope x hdint]
  have hE : (fun i => ν[fun ω => squaredDifferences (fun i => Y i ω) i]) =
      fun i => 2 * p * (1 - t) + a + -2 * a * x i := by
    funext i; rw [hEd i]; ring
  rw [hE]
  exact MathlibExt.Probability.FiniteProbability.olsSlope_affine hx (2 * p * (1 - t) + a) (-2 * a)

/-! ### Variances under joint normality -/

private theorem gaussian_variances {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
    [IsProbabilityMeasure ν] {n : ℕ} (x : Fin n → ℝ)
    (hx01 : ∀ i, x i ∈ Set.Icc 0 1) (Y : Fin n → Γ → ℝ × ℝ) (p a t : ℝ) (hp : 0 < p)
    (ha : 0 ≤ a) (ht : t < 1)
    (hMem : ∀ i, MemLp (fun ω => (Y i ω).1) 2 ν ∧ MemLp (fun ω => (Y i ω).2) 2 ν)
    (hMeans : ∀ i, ν[fun ω => (Y i ω).1] = ν[fun ω => (Y i ω).2])
    (hVariance : ∀ i, Var[fun ω => (Y i ω).1; ν] = p ∧ Var[fun ω => (Y i ω).2; ν] = p)
    (hAdditive : ∀ i, cov[fun ω => (Y i ω).1, fun ω => (Y i ω).2; ν] =
      p * t + a * (x i - 1 / 2))
    (hS : 0 < ∑ i, centered x i ^ 2) (hG : ∀ i, HasGaussianLaw (Y i) ν)
    (hInd : iIndepFun Y ν) :
    let d : Γ → Fin n → ℝ := fun ω => squaredDifferences (fun i => Y i ω)
    let b : Γ → ℝ := fun ω => slopeEstimate x (d ω)
    let h : Γ → ℝ := fun ω => heritabilityEstimate x (fun i => Y i ω) p
    let v := sharingVariance x
    let delta := a / (2 * p * (1 - t))
    let B := workingSlopeVariance n p t v
    let H := workingHeritabilityVariance n p t v
    Var[b; ν] =
        8 * (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) /
          (∑ i, centered x i ^ 2) ^ 2 ∧
      |Var[b; ν] - B| ≤ (2 * delta + delta ^ 2) * B ∧
      |Var[h; ν] - H| ≤ (2 * delta + delta ^ 2) * H ∧
      (∀ (pHat : Γ → ℝ), MemLp pHat 2 ν →
        Var[fun ω => linearizedHeritability x (fun i => Y i ω) (pHat ω) p a; ν] =
          Var[b; ν] / (4 * p ^ 2) + a ^ 2 * Var[pHat; ν] / p ^ 4 +
            a * cov[b, pHat; ν] / p ^ 3) ∧
      (2 * delta + delta ^ 2 < 1 →
        |waldNoncentrality (a / p) (Var[h; ν]) - waldNoncentrality (a / p) H| ≤
          waldNoncentrality (a / p) H * (2 * delta + delta ^ 2) /
            (1 - (2 * delta + delta ^ 2))) := by
  intro d b h v delta B H
  have hSnv : ∑ i, centered x i ^ 2 = n * v := sum_centered_sq_eq x
  have h1t : 0 < 1 - t := by linarith
  have hP : 0 < p * (1 - t) := mul_pos hp h1t
  have hB : B = 8 * p ^ 2 * (1 - t) ^ 2 / (n * v) := workingSlopeVariance_eq hp ht v
  have hH : H = 2 * (1 - t) ^ 2 / (n * v) := workingHeritabilityVariance_eq hp ht v
  have hHpos : 0 < H := by rw [hH, ← hSnv]; positivity
  have hbsum : b = ∑ i, fun ω => centered x i / (∑ j, centered x j ^ 2) * d ω i := by
    funext ω
    rw [Finset.sum_apply]
    exact slopeEstimate_eq_sum x (d ω)
  have hh : h = fun ω => -(1 / (2 * p)) * b ω :=
    funext fun ω => heritability_eq_mul_slope x (fun i => Y i ω) p
  have hDG : ∀ i, HasGaussianLaw ((fun ω => (Y i ω).1) - (fun ω => (Y i ω).2)) ν :=
    fun i => HasGaussianLaw.sub (hG i)
  have hdvar : ∀ i, Var[fun ω => d ω i; ν] = 8 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2 := by
    intro i
    obtain ⟨h0, hv⟩ := difference_moments (hMem i) (hMeans i) (hVariance i) (hAdditive i)
    refine (variance_sq_of_hasGaussianLaw (hDG i) h0).trans ?_
    rw [hv]
    ring
  have hdmem : ∀ i, MemLp (fun ω => d ω i) 2 ν := fun i => by
    have h4 := (hDG i).memLp (p := 2 * 2) (ENNReal.mul_ne_top (by simp) (by simp))
    simpa [d, squaredDifferences, Real.norm_eq_abs, Real.rpow_two, sq_abs,
      ENNReal.mul_div_cancel_right] using h4.norm_rpow_div 2
  have hXmem : ∀ i, MemLp (fun ω => centered x i / (∑ j, centered x j ^ 2) * d ω i) 2 ν :=
    fun i => (hdmem i).const_mul _
  have hindep : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j =>
      (fun ω => centered x i / (∑ k, centered x k ^ 2) * d ω i) ⟂ᵢ[ν]
        (fun ω => centered x j / (∑ k, centered x k ^ 2) * d ω j) := by
    intro i _ j _ hij
    exact (hInd.indepFun hij).comp
      (φ := fun z : ℝ × ℝ => centered x i / (∑ k, centered x k ^ 2) * (z.1 - z.2) ^ 2)
      (ψ := fun z : ℝ × ℝ => centered x j / (∑ k, centered x k ^ 2) * (z.1 - z.2) ^ 2)
      (by fun_prop) (by fun_prop)
  have hbmem : MemLp b 2 ν := by
    rw [hbsum]; exact memLp_finsetSum' _ fun i _ => hXmem i
  have hVb : Var[b; ν] = 8 * (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) /
      (∑ i, centered x i ^ 2) ^ 2 := by
    rw [hbsum, IndepFun.variance_sum (fun i _ => hXmem i) hindep]
    simp_rw [variance_const_mul, hdvar]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hδ : 0 ≤ delta := by simp only [delta]; positivity
  have hq : ∀ i, |(p * (1 - t) - a * (x i - 1 / 2)) ^ 2 - (p * (1 - t)) ^ 2| ≤
      (2 * delta + delta ^ 2) * (p * (1 - t)) ^ 2 := by
    intro i
    have hxi := hx01 i
    have hxa : |x i - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have he : |a * (x i - 1 / 2)| ≤ delta * (p * (1 - t)) := by
      rw [abs_mul, abs_of_nonneg ha]
      calc a * |x i - 1 / 2| ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left hxa ha
        _ = delta * (p * (1 - t)) := by simp only [delta]; field_simp
    have h1 : (a * (x i - 1 / 2)) ^ 2 ≤ (delta * (p * (1 - t))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
    have h2 := le_abs_self (a * (x i - 1 / 2))
    have h3 := neg_abs_le (a * (x i - 1 / 2))
    rw [abs_le]
    constructor <;> nlinarith [h1, h2, h3, he, hP, mul_le_mul_of_nonneg_left h2 hP.le,
      mul_le_mul_of_nonneg_left h3 hP.le, mul_le_mul_of_nonneg_left he hP.le]
  have hVbB : |Var[b; ν] - B| ≤ (2 * delta + delta ^ 2) * B := by
    rw [hVb, hB, ← hSnv]
    have hdiff : 8 * (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) /
          (∑ i, centered x i ^ 2) ^ 2 - 8 * p ^ 2 * (1 - t) ^ 2 / ∑ i, centered x i ^ 2 =
        8 * (∑ i, centered x i ^ 2 * ((p * (1 - t) - a * (x i - 1 / 2)) ^ 2 -
          (p * (1 - t)) ^ 2)) / (∑ i, centered x i ^ 2) ^ 2 := by
      have e1 : ∑ i, centered x i ^ 2 * ((p * (1 - t) - a * (x i - 1 / 2)) ^ 2 -
          (p * (1 - t)) ^ 2) = (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) -
            (∑ i, centered x i ^ 2) * (p * (1 - t)) ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1]
      generalize (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) = A
      field_simp
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by positivity : (0 : ℝ) < (∑ i, centered x i ^ 2) ^ 2)]
    calc 8 * |∑ i, centered x i ^ 2 * ((p * (1 - t) - a * (x i - 1 / 2)) ^ 2 -
            (p * (1 - t)) ^ 2)| / (∑ i, centered x i ^ 2) ^ 2
        ≤ 8 * (∑ i, centered x i ^ 2 * ((2 * delta + delta ^ 2) * (p * (1 - t)) ^ 2)) /
            (∑ i, centered x i ^ 2) ^ 2 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hq i) (sq_nonneg _)
      _ = (2 * delta + delta ^ 2) * (8 * p ^ 2 * (1 - t) ^ 2 / ∑ i, centered x i ^ 2) := by
          rw [← Finset.sum_mul]
          field_simp
  have hVh : Var[h; ν] = Var[b; ν] / (4 * p ^ 2) := by
    rw [hh, variance_const_mul]
    field_simp
    ring
  have hVhH : |Var[h; ν] - H| ≤ (2 * delta + delta ^ 2) * H := by
    rw [hVh, show H = B / (4 * p ^ 2) from rfl, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * p ^ 2), mul_div_assoc']
    exact div_le_div_of_nonneg_right hVbB (by positivity)
  refine ⟨hVb, hVbB, hVhH, fun pHat hpHat => ?_, fun hε => ?_⟩
  · have hlin : (fun ω => linearizedHeritability x (fun i => Y i ω) (pHat ω) p a) =
        fun ω => (-(1 / (2 * p)) * b ω + -(a / p ^ 2) * pHat ω) + a / p := by
      funext ω
      simp only [linearizedHeritability, b, d]
      field_simp
      ring
    rw [hlin, variance_add_const (X := fun ω => -(1 / (2 * p)) * b ω + -(a / p ^ 2) * pHat ω)
        ((hbmem.const_mul _).add (hpHat.const_mul _)).aestronglyMeasurable,
      variance_fun_add (hbmem.const_mul _) (hpHat.const_mul _), variance_const_mul,
      variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
    field_simp
    ring
  · obtain ⟨ε, hεdef⟩ : ∃ ε, ε = 2 * delta + delta ^ 2 := ⟨_, rfl⟩
    rw [← hεdef] at hVhH hε ⊢
    have hεnn : 0 ≤ ε := by rw [hεdef]; positivity
    have hε1 : 0 < 1 - ε := by linarith
    have hlow : (1 - ε) * H ≤ Var[h; ν] := by
      have := (abs_le.1 hVhH).1; linarith
    have hVpos : 0 < Var[h; ν] := lt_of_lt_of_le (mul_pos hε1 hHpos) hlow
    unfold waldNoncentrality
    have hθ : 0 ≤ (a / p) ^ 2 := sq_nonneg _
    rw [div_sub_div _ _ hVpos.ne' hHpos.ne',
      show (a / p) ^ 2 * H - Var[h; ν] * (a / p) ^ 2 = (a / p) ^ 2 * (H - Var[h; ν]) by ring,
      abs_div, abs_mul, abs_of_nonneg hθ, abs_of_pos (mul_pos hVpos hHpos), abs_sub_comm,
      div_le_iff₀ (mul_pos hVpos hHpos)]
    calc (a / p) ^ 2 * |Var[h; ν] - H| ≤ (a / p) ^ 2 * (ε * H) :=
          mul_le_mul_of_nonneg_left hVhH hθ
      _ ≤ (a / p) ^ 2 / H * ε / (1 - ε) * (Var[h; ν] * H) := by
          rw [show (a / p) ^ 2 / H * ε / (1 - ε) * (Var[h; ν] * H) =
              (a / p) ^ 2 * ε * Var[h; ν] / (1 - ε) by field_simp, le_div_iff₀ hε1]
          calc (a / p) ^ 2 * (ε * H) * (1 - ε) = ((a / p) ^ 2 * ε) * ((1 - ε) * H) := by ring
            _ ≤ ((a / p) ^ 2 * ε) * Var[h; ν] :=
                mul_le_mul_of_nonneg_left hlow (mul_nonneg hθ hεnn)

/-! ### The genome-wide sharing variance and the QTL comparison -/

private theorem tendstoInMeasure_genomeIBD {Ω Γ ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [Fintype ι] [Nonempty ι] {l : ι → ℝ}
    (M : FullSibHaldaneModel μ l) (hl : ∀ k, 0 < l k) (X : ℕ → Γ → ℝ) (hX : iIndepFun X ν)
    (hlawX : ∀ i, HasLaw (X i) (μ.map M.genomeIBD) ν) :
    TendstoInMeasure ν (fun m ω => sharingVariance (fun i : Fin m => X i.val ω)) atTop
      (fun _ => Var[M.genomeIBD; μ]) := by
  have hg := measurable_genomeIBD M
  have hgb : ∀ ω, ‖M.genomeIBD ω‖ ≤ 1 := fun ω => by
    have h := genomeIBD_mem_Icc M hl ω
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  have hρ : MemLp id 2 (μ.map M.genomeIBD) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2
      (MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hgb))
  have hT := tendstoInMeasure_sharingVariance X hX hlawX hρ
  rwa [variance_map aemeasurable_id hg.aemeasurable, Function.id_comp] at hT

private theorem qtl_equivalence {n : ℕ} (hn : 0 < n) {p a t : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (ht : t < 1) (vPop : ℝ) (hv : 0 < vPop) (q2 : ℝ) (hq2 : 0 ≤ q2) :
    (waldNoncentrality (a / p) (workingHeritabilityVariance n p t vPop) =
        waldNoncentrality q2 (workingHeritabilityVariance n p t (1 / 8)) ↔
          (a / p) ^ 2 * vPop = q2 ^ 2 / 8) ∧
      ((a / p) ^ 2 * vPop = q2 ^ 2 / 8 ↔ q2 = sqrt (8 * vPop) * (a / p)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1t : 0 < 1 - t := by linarith
  have hapos : 0 ≤ a / p := div_nonneg ha hp.le
  have hK : (0 : ℝ) < n / (2 * (1 - t) ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [working_wald hp ht, working_wald hp ht, mul_right_inj' hK.ne']
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have hq : q2 ^ 2 = 8 * vPop * (a / p) ^ 2 := by linarith
      rw [← Real.sqrt_sq hq2, hq, Real.sqrt_mul (by positivity), Real.sqrt_sq hapos]
    · intro h
      rw [h, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end Proof

/-- **Sib-pair Haseman–Elston heritability from realized genome-wide IBD.**

Condition on the observed sharing of `n` full-sib pairs with non-inbred parents. In the
additive model, the two phenotypes of each pair have equal means, variance `p = sigma_P^2`,
and covariance `p t + a (pi - 1/2)`, where `a = sigma_A^2`; dominance is absent. Independent
pairs and joint normality are the sampling assumptions. The hypotheses `hp` and `hDesign`
assume positive phenotypic variance and a nonconstant sharing design. The hypothesis `_haP`,
`a ≤ p`, keeps the additive variance within the phenotypic variance (a heritability `a / p` of
at most one); no conclusion needs it. The intercept absorbs the common covariance `p t - a/2`,
which is not required to vanish.

The centered regression has expected slope `-2 a` and gives `h2Hat = -betaHat / (2 pHat)`.
The normal squared-difference calculation gives the page's working variances and Wald
noncentrality. These are approximations, not exact finite-sample variances: the exact
conditional slope variance and a relative error bound are included. If
`delta = a / (2 p (1 - t))`, replacing conditional difference variances by their mean incurs
relative error at most `2 delta + delta^2`. The linearized variance displays the additional
denominator-variance and sampling-covariance terms; the reported approximation drops these
terms as well. No equality for the variance of the nonlinear plug-in ratio is asserted.

The predictor variance in a conditional finite sample is empirical. The i.i.d. convergence
clause connects it to the variance of the existing Haldane genome-sharing model. Single-locus
specialization uses that model's locus variance `1/8`. QTL equivalence compares the same `n`
and `t`. The human illustration uses the long-chromosome approximation with 22 autosomes and
35 Morgans, retaining the prerequisite's exact exponential remainder separately. Here a
parameter representing `h^2` or `q^2` is squared to express `h^4` or `q^4`.

An arbitrary shared additive family shift cancels from differences and the slope. This is the
within-family environmental interpretation; it does not remove the additive covariance and
sampling assumptions above, and phenotypic variance must still refer to the trait studied.

Source: P. M. Visscher, S. E. Medland, M. A. R. Ferreira et al.,
*Assumption-free estimation of heritability from genome-wide identity-by-descent sharing
between full siblings*, PLoS Genetics 2 (2006), e41, doi:10.1371/journal.pgen.0020041,
Materials and Methods, “Sampling variance of estimators of genetic variance” and
“Variance of genome-wide IBD sharing”. -/
public theorem sib_pair_haseman_elston
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] [Nonempty ι] (l : ι → ℝ)
    (M : FullSibHaldaneModel μ l) (hl : ∀ k, 0 < l k)
    (n : ℕ) (hn : 0 < n) (realizations : Fin n → Ω)
    (Y : Fin n → Γ → ℝ × ℝ) (p a t : ℝ)
    (hp : 0 < p) (ha : 0 ≤ a) (_haP : a ≤ p) (ht : t < 1)
    (hMem : ∀ i, MemLp (fun ω => (Y i ω).1) 2 ν ∧
      MemLp (fun ω => (Y i ω).2) 2 ν)
    (hMeans : ∀ i, ν[fun ω => (Y i ω).1] = ν[fun ω => (Y i ω).2])
    (hVariance : ∀ i, Var[fun ω => (Y i ω).1; ν] = p ∧
      Var[fun ω => (Y i ω).2; ν] = p)
    (hAdditive : ∀ i, cov[fun ω => (Y i ω).1, fun ω => (Y i ω).2; ν] =
      p * t + a * (M.genomeIBD (realizations i) - 1 / 2))
    (hDesign : 0 < sharingVariance (fun i => M.genomeIBD (realizations i))) :
    let x : Fin n → ℝ := fun i => M.genomeIBD (realizations i)
    let d : Γ → Fin n → ℝ := fun ω => squaredDifferences (fun i => Y i ω)
    let b : Γ → ℝ := fun ω => slopeEstimate x (d ω)
    let h : Γ → ℝ := fun ω => heritabilityEstimate x (fun i => Y i ω) p
    let v := sharingVariance x
    let delta := a / (2 * p * (1 - t))
    let B := workingSlopeVariance n p t v
    let H := workingHeritabilityVariance n p t v
    (∀ ω, b ω = (∑ i, centered x i * d ω i) / (∑ i, centered x i ^ 2) ∧
      ∀ alpha beta : ℝ,
        (∑ i, (d ω i - (sampleMean (d ω) - b ω * sampleMean x) - b ω * x i) ^ 2) ≤
          ∑ i, (d ω i - alpha - beta * x i) ^ 2) ∧
    (∀ i, ν[fun ω => d ω i] = 2 * p * (1 - t) + a - 2 * a * x i) ∧
    ν[b] = -2 * a ∧
    (∀ ω pHat, heritabilityEstimate x (fun i => Y i ω) pHat = -b ω / (2 * pHat)) ∧
    ν[h] = a / p ∧
    B = 8 * p ^ 2 * (1 - t) ^ 2 / (n * v) ∧
    H = 2 * (1 - t) ^ 2 / (n * v) ∧
    waldNoncentrality (a / p) H = n * (a / p) ^ 2 * v / (2 * (1 - t) ^ 2) ∧
    ((∀ i, HasGaussianLaw (Y i) ν) → iIndepFun Y ν →
      Var[b; ν] =
        8 * (∑ i, centered x i ^ 2 * (p * (1 - t) - a * (x i - 1 / 2)) ^ 2) /
          (∑ i, centered x i ^ 2) ^ 2 ∧
      |Var[b; ν] - B| ≤ (2 * delta + delta ^ 2) * B ∧
      |Var[h; ν] - H| ≤ (2 * delta + delta ^ 2) * H ∧
      (∀ (pHat : Γ → ℝ), MemLp pHat 2 ν →
        Var[fun ω => linearizedHeritability x (fun i => Y i ω) (pHat ω) p a; ν] =
          Var[b; ν] / (4 * p ^ 2) + a ^ 2 * Var[pHat; ν] / p ^ 4 +
            a * cov[b, pHat; ν] / p ^ 3) ∧
      (2 * delta + delta ^ 2 < 1 →
        |waldNoncentrality (a / p) (Var[h; ν]) - waldNoncentrality (a / p) H| ≤
          waldNoncentrality (a / p) H * (2 * delta + delta ^ 2) /
            (1 - (2 * delta + delta ^ 2)))) ∧
    (∀ k, ∀ z ∈ Set.Icc 0 (l k), Var[M.ibdProportion k z; μ] = 1 / 8) ∧
    (workingSlopeVariance n p t (1 / 8) = 64 * p ^ 2 * (1 - t) ^ 2 / n ∧
      workingHeritabilityVariance n p t (1 / 8) = 16 * (1 - t) ^ 2 / n ∧
      ∀ q2 : ℝ, waldNoncentrality q2 (workingHeritabilityVariance n p t (1 / 8)) =
        n * q2 ^ 2 / (16 * (1 - t) ^ 2)) ∧
    (∀ vPop : ℝ, 0 < vPop → ∀ q2 : ℝ, 0 ≤ q2 →
      (waldNoncentrality (a / p) (workingHeritabilityVariance n p t vPop) =
        waldNoncentrality q2 (workingHeritabilityVariance n p t (1 / 8)) ↔
          (a / p) ^ 2 * vPop = q2 ^ 2 / 8) ∧
      ((a / p) ^ 2 * vPop = q2 ^ 2 / 8 ↔ q2 = sqrt (8 * vPop) * (a / p))) ∧
    |sqrt (8 * (1 / (16 * 35) - 22 / (64 * 35 ^ 2)) : ℝ) - 0.11| < 0.005 ∧
    Var[M.genomeIBD; μ] =
      1 / (16 * ∑ k, l k) - (Fintype.card ι : ℝ) / (64 * (∑ k, l k) ^ 2) +
        (∑ k, exp (-(4 * l k))) / (64 * (∑ k, l k) ^ 2) ∧
    (∀ (X : ℕ → Γ → ℝ), iIndepFun X ν →
      (∀ i, HasLaw (X i) (μ.map M.genomeIBD) ν) →
      TendstoInMeasure ν
        (fun m ω => sharingVariance (fun i : Fin m => X i.val ω)) atTop
        (fun _ => Var[M.genomeIBD; μ])) ∧
    (∀ (C : Fin n → Γ → ℝ) ω,
      slopeEstimate x (squaredDifferences (fun i =>
        ((Y i ω).1 + C i ω, (Y i ω).2 + C i ω))) = b ω ∧
      ∀ pHat, heritabilityEstimate x (fun i =>
        ((Y i ω).1 + C i ω, (Y i ω).2 + C i ω)) pHat =
          heritabilityEstimate x (fun i => Y i ω) pHat) := by
  intro x d b h v delta B H
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (0 : ℝ) < ∑ i, centered x i ^ 2 := by
    rw [sum_centered_sq_eq]; exact mul_pos hn' hDesign
  have hx01 : ∀ i, x i ∈ Set.Icc 0 1 := fun i => genomeIBD_mem_Icc M hl (realizations i)
  obtain ⟨hEd, hEb⟩ := integral_squaredDifferences_slope x Y p a t hMem hMeans hVariance
    hAdditive hS
  obtain ⟨hlocus, -, -, ⟨-, hgenome, -, -⟩, -⟩ := M.variance_ibd_sharing hl
  refine ⟨fun ω => ⟨slopeEstimate_eq x (d ω), fun α β => ols_le x (d ω) α β⟩, hEd, hEb,
    fun ω pHat => rfl, ?_, workingSlopeVariance_eq hp ht v,
    workingHeritabilityVariance_eq hp ht v, ?_,
    fun hG hInd => gaussian_variances x hx01 Y p a t hp ha ht hMem hMeans hVariance
      hAdditive hS hG hInd,
    fun k z hz => by obtain ⟨-, hvar, -⟩ := hlocus k z hz; exact hvar, ?_,
    fun vPop hv q2 hq2 => qtl_equivalence hn hp ha ht vPop hv q2 hq2, ?_,
    hgenome,
    fun X hX hlawX => tendstoInMeasure_genomeIBD M hl X hX hlawX, ?_⟩
  · -- the mean of the heritability estimate
    have hh : h = fun ω => -(1 / (2 * p)) * b ω :=
      funext fun ω => heritability_eq_mul_slope x (fun i => Y i ω) p
    rw [hh, integral_const_mul, hEb]
    field_simp
  · -- the working Wald noncentrality
    rw [working_wald hp ht]
    ring
  · -- the single-locus specialization
    refine ⟨by rw [workingSlopeVariance_eq hp ht]; field_simp; ring,
      by rw [workingHeritabilityVariance_eq hp ht]; field_simp; ring, fun q2 => ?_⟩
    rw [working_wald hp ht]
    have h1t := sub_pos.mpr ht
    field_simp
    ring
  · -- the human illustration
    rw [abs_sub_lt_iff]
    have hlo : (0.105 : ℝ) < Real.sqrt (8 * (1 / (16 * 35) - 22 / (64 * 35 ^ 2))) :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hhi : Real.sqrt (8 * (1 / (16 * 35) - 22 / (64 * 35 ^ 2)) : ℝ) < 0.115 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    constructor <;> linarith
  · -- a shared family shift cancels
    intro C ω
    have hsd : squaredDifferences (fun i => ((Y i ω).1 + C i ω, (Y i ω).2 + C i ω)) =
        squaredDifferences (fun i => Y i ω) := by
      funext i
      simp only [squaredDifferences, add_sub_add_right_eq_sub]
    exact ⟨by rw [hsd], fun pHat => by simp only [heritabilityEstimate, hsd]⟩

end WantedExt.Biology.SibPairHasemanElstonWanted
