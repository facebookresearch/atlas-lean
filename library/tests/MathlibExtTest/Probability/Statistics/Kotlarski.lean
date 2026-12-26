/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Kotlarski
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Repeated-measurement tests with zeros of the observed characteristic function -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.RepeatedMeasurements Set Complex
namespace MathlibExtTest.Probability.Kotlarski

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev signLaw := bernoulliMeasure (1 : ℝ) (-1) half
private abbrev zeroLaw := Measure.dirac (0 : ℝ)

private lemma cf (t : ℝ) : charFun signLaw t = (Real.cos t : ℂ) := by
  rw [charFun_apply_real, integral_bernoulliMeasure, Complex.ofReal_cos]
  simp only [Complex.real_smul, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
  linear_combination -(Complex.two_cos (t : ℂ)) / 2

private lemma observed (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (t : ℝ) :
    charFun (readingLaw signLaw zeroLaw ξ).fst t = (Real.cos t : ℂ) := by
  simp [charFun_fst_readingLaw, cf]

private lemma dense_obs (ξ : Measure ℝ) [IsProbabilityMeasure ξ] :
    Dense {t | charFun (readingLaw signLaw zeroLaw ξ).fst t ≠ 0} := by
  let v (k : ℤ) : ℝ := (2 * (k : ℝ) + 1) * Real.pi / 2
  apply ((countable_range v).dense_compl ℝ).mono
  intro t ht he; rw [observed, Complex.ofReal_eq_zero] at he
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 he; exact ht ⟨k, hk.symm⟩

-- Nowhere-vanishing fails even at a known frequency, while the weaker hypothesis still holds.
example (ξ : Measure ℝ) [IsProbabilityMeasure ξ] :
    charFun (readingLaw signLaw zeroLaw ξ).fst (Real.pi / 2) = 0 ∧
      Dense {t | charFun (readingLaw signLaw zeroLaw ξ).fst t ≠ 0} := by
  exact ⟨by rw [observed, Real.cos_pi_div_two, Complex.ofReal_zero], dense_obs ξ⟩

-- An arbitrary second error is allowed. Fixing the lower median of the first error is enough.
example (ξ μ ν ξ' : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ']
    (h : readingLaw signLaw zeroLaw ξ = readingLaw μ ν ξ')
    (hm : cdfQuantile ν (1 / 2) = cdfQuantile zeroLaw (1 / 2)) :
    μ = signLaw ∧ ν = zeroLaw ∧ ξ' = ξ :=
  eq_of_readingLaw_eq_of_error_quantile _ _ _ _ _ _ (dense_obs ξ) (by constructor <;> norm_num) hm h

-- Without the location anchor a nonzero shift genuinely leaves the whole joint law unchanged.
example : readingLaw signLaw zeroLaw zeroLaw =
    readingLaw (signLaw.map (· + 3)) (Measure.dirac (-3)) (Measure.dirac (-3)) := by
  apply (readingLaw_eq_iff_shift _ _ _ _ _ _ (dense_obs _)).2
  exact ⟨3, rfl, by simp [Measure.map_dirac], by simp [Measure.map_dirac]⟩

-- Replacing a shared sign by two independent signs preserves each marginal, not their joint law.
example : (readingLaw signLaw zeroLaw zeroLaw).fst = (readingLaw zeroLaw signLaw signLaw).fst ∧
    (readingLaw signLaw zeroLaw zeroLaw).snd = (readingLaw zeroLaw signLaw signLaw).snd ∧
    readingLaw signLaw zeroLaw zeroLaw ≠ readingLaw zeroLaw signLaw signLaw := by
  have diag : readingLaw signLaw zeroLaw zeroLaw = signLaw.map (fun z ↦ (z, z)) := by
    rw [readingLaw, Measure.dirac_prod_dirac, Measure.prod_dirac,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp
  have prod : readingLaw zeroLaw signLaw signLaw = signLaw.prod signLaw := by
    rw [readingLaw, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id (μ := signLaw.prod signLaw) using 2; ext p <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [diag, prod, Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]; simp
  · rw [diag, prod, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]; simp
  · intro he
    obtain ⟨c, eq, _, _⟩ := (readingLaw_eq_iff_shift _ _ _ _ _ _ (dense_obs _)).1 he
    have hh := congrArg (fun m : Measure ℝ ↦ charFun m (Real.pi / 2)) eq
    change charFun zeroLaw _ = charFun (signLaw.map (· + c)) _ at hh
    rw [charFun_map_add_const, cf, Real.cos_pi_div_two] at hh; simp at hh

-- Neumann's two-replicate dyadic condition is equivalent to dense nonvanishing:
-- each dyadic rescaling preserves the open dense set, and their intersection is dense.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Dense {t : ℝ | charFun μ t ≠ 0} ↔
      Dense {t : ℝ | ∀ k : ℕ, charFun μ (t * (2⁻¹ : ℝ) ^ k) ≠ 0} := by
  let S := {t : ℝ | charFun μ t ≠ 0}
  let d (k : ℕ) := Homeomorph.mulRight₀ ((2⁻¹ : ℝ) ^ k) (by positivity)
  have openS : IsOpen S := isOpen_ne_fun continuous_charFun continuous_const
  constructor
  · intro hd
    have H := dense_iInter_of_isOpen_nat (f := fun k ↦ d k ⁻¹' S)
      (fun k ↦ openS.preimage (d k).continuous) (fun k ↦ hd.preimage (d k).isOpenMap)
    apply H.mono; intro t ht k; exact mem_iInter.1 ht k
  · intro hd; apply hd.mono; intro t ht; simpa using ht 0

-- For a fair sign the lower median is the left atom, not the midpoint of the two atoms.
private lemma sign_lower_median : cdfQuantile signLaw (1 / 2) = -1 := by
  apply eq_of_forall_ge_iff; intro x
  rw [cdfQuantile_le_iff _ (by constructor <;> norm_num), cdf_eq_real,
    bernoulliMeasure_real_apply _ measurableSet_Iic]
  simp only [mem_Iic]
  split_ifs <;> norm_num [half, unitInterval.symm] at * <;> linarith

-- The observed transform now has double zeros: both signal and first error are fair signs.
-- Prescribing the numerical median of the first error still works for arbitrary second errors.
example (ξ μ ν ξ' : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ']
    (h : readingLaw signLaw signLaw ξ = readingLaw μ ν ξ') (hm : cdfQuantile ν (1 / 2) = -1) :
    μ = signLaw ∧ ν = signLaw ∧ ξ' = ξ := by
  have hd : Dense {t | charFun (readingLaw signLaw signLaw ξ).fst t ≠ 0} := by
    apply (dense_obs ξ).mono; intro t ht
    change charFun (readingLaw signLaw zeroLaw ξ).fst t ≠ 0 at ht
    rw [observed] at ht
    change charFun (readingLaw signLaw signLaw ξ).fst t ≠ 0
    rw [charFun_fst_readingLaw, cf]; exact mul_ne_zero ht ht
  exact eq_of_readingLaw_eq_of_error_quantile _ _ _ _ _ _ hd
    (by constructor <;> norm_num) (hm.trans sign_lower_median.symm) h

end MathlibExtTest.Probability.Kotlarski
