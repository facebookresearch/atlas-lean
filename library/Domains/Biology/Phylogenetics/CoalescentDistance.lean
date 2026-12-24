/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.JukesCantor
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential

/-!
# Two-leaf distance laws under the coalescent

At divergence `2τ`, the count of differences at one locus has a binomial law mixed over
an exponential waiting time of rate one. At divergence `2 - 2f`, the contribution from
waiting times above `f` is the law at divergence `2` scaled by `exp (-f)`. The remaining
mass is at most `f`. For `m` independent loci, the sum of testing errors is at least
`exp (-m f)` for `0 ≤ f ≤ 1`, independently of the sequence length.

The model is the one in the setting of the ATLAS page on the number of loci needed to
detect a short branch from sequence distances.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal unitInterval

noncomputable section

namespace MathlibExt.Biology.Phylogenetics.CoalescentDistance

open JukesCantor

/-- Conditional mismatch probability for one site at divergence `2τ` and waiting time `z`.
The Jukes–Cantor rate is `3/4` and the path length is `2(τ + z)`, truncated below at zero
so the probability is defined for all real inputs. -/
def mismatch (τ z : ℝ) : I :=
  ⟨pDiff (3 / 4) (2 * max (τ + z) 0) 0, by
    have h := pDiff_mem_Ico (μ := 3 / 4) (t := 2 * max (τ + z) 0) (by positivity) 0
    exact ⟨h.1, h.2.le.trans (by norm_num)⟩⟩

/-- The conditional mismatch probability is nonnegative and strictly below `3/4`,
including at zero path length. -/
theorem mismatch_mem_Ico (τ z : ℝ) : (mismatch τ z : ℝ) ∈ Ico 0 (3 / 4) :=
  pDiff_mem_Ico (μ := 3 / 4) (t := 2 * max (τ + z) 0) (by positivity) 0

/-- At nonnegative divergence and waiting time the mismatch probability is
`3/4 · (1 - exp (-2(τ + z)))`. -/
theorem mismatch_eq {τ z : ℝ} (hτ : 0 ≤ τ) (hz : 0 ≤ z) :
    (mismatch τ z : ℝ) = 3 / 4 * (1 - exp (-2 * (τ + z))) := by
  simp only [mismatch, pDiff_eq, max_eq_left (add_nonneg hτ hz)]
  ring_nf

/-- Given waiting time `z`, the distance at one locus of length `k` has the binomial
law with `k` trials and success probability `mismatch τ z`. -/
def conditionalDistance (k : ℕ) (τ z : ℝ) : Measure ℕ :=
  binomial k (mismatch τ z)

instance instIsProbabilityMeasureConditionalDistance (k : ℕ) (τ z : ℝ) :
    IsProbabilityMeasure (conditionalDistance k τ z) := by
  unfold conditionalDistance
  infer_instance

/-- The mass at distance `j` given waiting time `z`, for `k` sites. For `j > k` the
binomial coefficient vanishes and the natural number exponent `k - j` is zero. -/
theorem conditionalDistance_real_singleton (k j : ℕ) (τ z : ℝ) :
    (conditionalDistance k τ z).real {j} =
      k.choose j * (mismatch τ z : ℝ) ^ j * (1 - (mismatch τ z : ℝ)) ^ (k - j) :=
  binomial_real_singleton k j _

/-- The conditional count is almost surely at most the number of sites, even for `k = 0`. -/
theorem ae_le_conditionalDistance (k : ℕ) (τ z : ℝ) :
    ∀ᵐ j ∂conditionalDistance k τ z, j ≤ k :=
  ae_le_of_hasLaw_binomial (n := k) (p := mismatch τ z) HasLaw.id

/-- The conditional distance law is measurable in the waiting time. -/
theorem measurable_conditionalDistance (k : ℕ) (τ : ℝ) : Measurable (conditionalDistance k τ) := by
  change Measurable (fun z => conditionalDistance k τ z)
  simp only [conditionalDistance, binomial_eq_sum_dirac, mismatch, pDiff_eq]
  fun_prop

/-- Single-locus law of the count of mismatches at `k` sites. At divergence `2τ` with
`τ ≥ 0`, the waiting time has the unit exponential law. The null and shortened trees use
`τ = 1` and `τ = 1 - f` respectively, with `0 ≤ f ≤ 1`. -/
def locusDistance (k : ℕ) (τ : ℝ) : Measure ℕ :=
  (expMeasure 1).bind (conditionalDistance k τ)

/-- The probability of any set of distances is the integral of its conditional binomial
probability against the unit exponential waiting-time law. -/
theorem locusDistance_apply (k : ℕ) (τ : ℝ) (s : Set ℕ) :
    locusDistance k τ s = ∫⁻ z, conditionalDistance k τ z s ∂expMeasure 1 :=
  Measure.bind_apply (to_countable s).measurableSet
    (measurable_conditionalDistance k τ).aemeasurable

instance instIsProbabilityMeasureLocusDistance (k : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (locusDistance k τ) where
  measure_univ := by
    have := isProbabilityMeasure_expMeasure (r := 1) one_pos
    simp [locusDistance_apply]

/-- Mixing over the waiting time preserves the bound of `k` on the mismatch count. -/
theorem ae_le_locusDistance (k : ℕ) (τ : ℝ) : ∀ᵐ j ∂locusDistance k τ, j ≤ k := by
  rw [ae_iff, locusDistance_apply]
  simp_rw [ae_iff.mp (ae_le_conditionalDistance k τ _), lintegral_zero]

/-- Joint law of the mismatch counts at `m` independent loci of length `k`, each with
its own unit exponential waiting time. For `m = 0` the observation is the empty vector. -/
def lociDistance (m k : ℕ) (τ : ℝ) : Measure (Fin m → ℕ) :=
  Measure.pi fun _ => locusDistance k τ

instance instIsProbabilityMeasureLociDistance (m k : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (lociDistance m k τ) := by
  unfold lociDistance
  infer_instance

/-- The probability of a vector of distances is the product of its single-locus masses. -/
theorem lociDistance_singleton (m k : ℕ) (τ : ℝ) (x : Fin m → ℕ) :
    lociDistance m k τ {x} = ∏ i, locusDistance k τ {x i} :=
  Measure.pi_singleton _ _

/-- With no shortening, the one-locus and joint distance laws agree with the null laws. -/
theorem zero_shortening (m k : ℕ) :
    locusDistance k (1 - 0) = locusDistance k 1 ∧
      lociDistance m k (1 - 0) = lociDistance m k 1 := by simp

private theorem exp_tail_shift {f : ℝ} (hf : 0 ≤ f) :
    (expMeasure 1).restrict (Ioi f) =
      ENNReal.ofReal (exp (-f)) • (expMeasure 1).map (fun z => z + f) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  apply Measure.ext_of_Iic
  intro x
  have hpre : (fun z => z + f) ⁻¹' Iic x = Iic (x - f) := by
    ext z
    exact le_sub_iff_add_le.symm
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, smul_apply,
    smul_eq_mul, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre,
    ← ofReal_measureReal (μ := expMeasure 1) (s := Iic (x - f)), ← cdf_eq_real,
    cdf_expMeasure_eq one_pos]
  by_cases h : f ≤ x
  · rw [ite_eq_left (sub_nonneg.mpr h), ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ofReal_measureReal (μ := expMeasure 1) (s := Ioc f x), ← Iic_sdiff_Iic,
      measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
      cdf_expMeasure_eq one_pos, cdf_expMeasure_eq one_pos, ite_eq_left (hf.trans h),
      ite_eq_left hf]
    congr 1
    rw [one_mul, one_mul, one_mul, mul_sub, mul_one, ← exp_add,
      show -f + -(x - f) = -x by ring]
    ring
  · rw [ite_eq_right (mt sub_nonneg.mp h), Ioc_eq_empty_of_le (le_of_not_ge h)]
    simp

/-- The part of the shortened tree's distance law from waiting times at most `f`.
It is an unnormalised measure, including when `f = 0`. -/
def earlyDistance (k : ℕ) (f : ℝ) : Measure ℕ :=
  ((expMeasure 1).restrict (Iic f)).bind (conditionalDistance k (1 - f))

/-- For nonnegative `f`, the early part has total mass `1 - exp (-f)`, at most `f`. -/
theorem earlyDistance_mass (k : ℕ) {f : ℝ} (hf : 0 ≤ f) :
    earlyDistance k f univ = ENNReal.ofReal (1 - exp (-f)) ∧
      earlyDistance k f univ ≤ ENNReal.ofReal f := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [earlyDistance, Measure.bind_apply MeasurableSet.univ
    (measurable_conditionalDistance k (1 - f)).aemeasurable]
  simp only [measure_univ, lintegral_one, Measure.restrict_apply_univ]
  rw [← ofReal_measureReal (μ := expMeasure 1) (s := Iic f), ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, ite_eq_left hf, one_mul]
  exact ⟨rfl, ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-f)])⟩

/-- For shortening `0 ≤ f ≤ 1`, the single-locus law at divergence `2 - 2f` is the sum
of the early part and `exp (-f)` times the null law at divergence `2`. -/
theorem locusDistance_mixture (k : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    locusDistance k (1 - f) =
      earlyDistance k f + ENNReal.ofReal (exp (-f)) • locusDistance k 1 := by
  have hm := measurable_conditionalDistance k (1 - f)
  have hshift : (fun z : ℝ => conditionalDistance k (1 - f) (z + f)) =
      conditionalDistance k 1 := by
    funext z
    simp only [conditionalDistance, mismatch, show 1 - f + (z + f) = 1 + z by ring]
  have htail : ((expMeasure 1).restrict (Ioi f)).bind (conditionalDistance k (1 - f)) =
      ENNReal.ofReal (exp (-f)) • locusDistance k 1 := by
    rw [exp_tail_shift hf.1, Measure.bind_smul _ _ hm.aemeasurable,
      Measure.bind_map (by fun_prop) hm.aemeasurable, hshift, locusDistance]
  rw [← htail, ← compl_Iic]
  ext s hs
  rw [locusDistance, earlyDistance, add_apply, Measure.bind_apply hs hm.aemeasurable,
    Measure.bind_apply hs hm.aemeasurable, Measure.bind_apply hs hm.aemeasurable,
    lintegral_add_compl _ measurableSet_Iic]

private theorem lociDistance_domination (m k : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (s : Set (Fin m → ℕ)) :
    ENNReal.ofReal (exp (m * -f)) * lociDistance m k 1 s ≤ lociDistance m k (1 - f) s := by
  have hsum (μ : Measure (Fin m → ℕ)) : μ s = ∑' x : s, μ {x.val} :=
    (tsum_measure_preimage_singleton (μ := μ) (f := id) (to_countable s)
      (fun _ _ => measurableSet_singleton _)).symm
  rw [hsum, hsum (lociDistance m k (1 - f)), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  have hprod : (∏ _ : Fin m, ENNReal.ofReal (exp (-f))) = ENNReal.ofReal (exp (-f)) ^ m :=
    by simp
  rw [lociDistance_singleton, lociDistance_singleton, exp_nat_mul,
    ENNReal.ofReal_pow (exp_pos _).le, ← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [locusDistance_mixture k hf, add_apply, smul_apply, smul_eq_mul]
  exact le_add_self

/-- For any rejection set `s` of distance vectors, the sum of the false positive probability
at divergence `2` and the false negative probability at divergence `2 - 2f` is at least
`exp (-m f)` for `0 ≤ f ≤ 1`. This bound holds for every number `m` of independent loci
and every length `k`, including zero. -/
theorem exp_le_error_sum (m k : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (s : Set (Fin m → ℕ)) :
    exp (m * -f) ≤ (lociDistance m k 1).real s + (lociDistance m k (1 - f)).real sᶜ := by
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (lociDistance_domination m k hf sᶜ)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ← measureReal_def,
    ← measureReal_def, measureReal_compl (to_countable s).measurableSet, probReal_univ] at h
  have he : exp (m * -f) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (neg_nonpos.mpr hf.1))
  nlinarith [measureReal_nonneg (μ := lociDistance m k 1) (s := s)]

end MathlibExt.Biology.Phylogenetics.CoalescentDistance
