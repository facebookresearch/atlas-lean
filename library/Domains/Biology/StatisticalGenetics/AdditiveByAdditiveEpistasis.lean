/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.FisherDecomposition
public import Domains.Biology.StatisticalGenetics.ExpectedAdditiveFraction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Additive-by-additive epistasis and allele frequency

The definitions in `WantedExt.Biology.AdditiveByAdditiveEpistasisWanted` are
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.haplotypeFreq`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.epistaticValue`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.marginalB`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.marginalC`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.additiveVariance`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.interactionValue`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.interactionVariance`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.geneticVariance`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.additiveFraction`,
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.jointExpectation`, and
`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.expectedAdditiveFraction`.
They describe the two-locus model and independent averaging of its variances.

## Main results

`WantedExt.Biology.AdditiveByAdditiveEpistasisWanted.additiveByAdditiveEpistasis_eq`
gives its variance formulas, fixation limits, uniform and neutral averages,
and neutral asymptotics for nonzero variation.

## References

W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly
additive genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008,
Theory ("Additive × Additive Model") and Results ("Two Locus Additive × Additive Model"),
https://doi.org/10.1371/journal.pgen.1000008.
-/

@[expose] public section

namespace WantedExt.Biology.AdditiveByAdditiveEpistasisWanted

open Filter
open scoped BigOperators Topology
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open WantedExt.Biology.ExpectedAdditiveFractionWanted
  (uniformExpectation neutralExpectation neutralNormalizer)

/-- Frequencies of the four haplotypes in linkage equilibrium. Drawing two independently
gives Hardy–Weinberg proportions at both biallelic loci. -/
def haplotypeFreq (p q : ℝ) (i : Bool × Bool) : ℝ :=
  biallelicFreq p i.1 * biallelicFreq q i.2

/-- Genotypic value `a(1 + x_B x_C)`, with homozygote/heterozygote codes `1, 0, -1`.
The first coordinate is the allele at `B`, and the second is the allele at `C`. -/
def epistaticValue (a : ℝ) (i j : Bool × Bool) : ℝ :=
  a * (1 + biallelicValue 1 0 i.1 j.1 * biallelicValue 1 0 i.2 j.2)

/-- Marginal genotypic value at `B`, averaging the model over both alleles at `C`. -/
noncomputable def marginalB (a q : ℝ) (b b' : Bool) : ℝ :=
  ∑ c, ∑ c', biallelicFreq q c * biallelicFreq q c' *
    epistaticValue a (b, c) (b', c')

/-- Marginal genotypic value at `C`, averaging the model over both alleles at `B`. -/
noncomputable def marginalC (a p : ℝ) (c c' : Bool) : ℝ :=
  ∑ b, ∑ b', biallelicFreq p b * biallelicFreq p b' *
    epistaticValue a (b, c) (b', c')

/-- Sum of Fisher's additive variances of the model's two marginal genotypic values. -/
noncomputable def additiveVariance (a p q : ℝ) : ℝ :=
  addVar (biallelicFreq p) (marginalB a q) +
    addVar (biallelicFreq q) (marginalC a p)

/-- Interaction residual after removing the population mean and both centered marginals. -/
noncomputable def interactionValue (a p q : ℝ) (i j : Bool × Bool) : ℝ :=
  let M := meanValue (haplotypeFreq p q) (epistaticValue a)
  epistaticValue a i j - M - (marginalB a q i.1 j.1 - M) -
    (marginalC a p i.2 j.2 - M)

/-- Weighted mean square of the model's interaction residual. -/
noncomputable def interactionVariance (a p q : ℝ) : ℝ :=
  meanValue (haplotypeFreq p q) (fun i j => interactionValue a p q i j ^ 2)

/-- Total genetic variance of the two-locus genotypic value. -/
noncomputable def geneticVariance (a p q : ℝ) : ℝ :=
  genVar (haplotypeFreq p q) (epistaticValue a)

/-- The additive fraction V_A/V_G at allele frequencies p and q: the model's additive variance
divided by its total genetic variance, meaningful when V_G > 0. -/
noncomputable def additiveFraction (a p q : ℝ) : ℝ :=
  additiveVariance a p q / geneticVariance a p q

/-- Independent averaging of both allele frequencies using the same one-locus operator. -/
noncomputable def jointExpectation (E : (ℝ → ℝ) → ℝ) (v : ℝ → ℝ → ℝ) : ℝ :=
  E (fun p => E (fun q => v p q))

/-- Ratio of expected additive variance to expected total genetic variance. -/
noncomputable def expectedAdditiveFraction (E : (ℝ → ℝ) → ℝ) (a : ℝ) : ℝ :=
  jointExpectation E (additiveVariance a) / jointExpectation E (geneticVariance a)

private theorem mean_formula (a p q : ℝ) :
    meanValue (haplotypeFreq p q) (epistaticValue a) =
      2 * a * (p * q + (1 - p) * (1 - q)) := by
  simp [meanValue, haplotypeFreq, epistaticValue, Fintype.sum_prod_type,
    biallelicFreq, biallelicValue]
  ring

private theorem additive_formula (a p q : ℝ) :
    additiveVariance a p q = a ^ 2 *
      (2 * p * (1 - p) + 2 * q * (1 - q) -
        4 * (2 * p * (1 - p)) * (2 * q * (1 - q))) := by
  simp [additiveVariance, addVar, avgEffect, meanValue, marginalB, marginalC,
    epistaticValue, biallelicFreq, biallelicValue]
  ring

private theorem interaction_formula (a p q : ℝ) :
    interactionVariance a p q = a ^ 2 * (2 * p * (1 - p)) *
      (2 * q * (1 - q)) := by
  simp [interactionVariance, interactionValue, meanValue, marginalB,
    marginalC, haplotypeFreq, epistaticValue, Fintype.sum_prod_type,
    biallelicFreq, biallelicValue]
  ring

private theorem genetic_formula (a p q : ℝ) :
    geneticVariance a p q = a ^ 2 *
      (2 * p * (1 - p) + 2 * q * (1 - q) -
        3 * (2 * p * (1 - p)) * (2 * q * (1 - q))) := by
  simp [geneticVariance, genVar, meanValue, haplotypeFreq,
    epistaticValue, Fintype.sum_prod_type, biallelicFreq,
    biallelicValue]
  ring

private theorem fraction_formula (a p q : ℝ) (ha : a ≠ 0)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (h : 0 < 2 * p * (1 - p) + 2 * q * (1 - q)) :
    0 < geneticVariance a p q ∧ additiveFraction a p q =
      1 - (2 * p * (1 - p)) * (2 * q * (1 - q)) /
        (2 * p * (1 - p) + 2 * q * (1 - q) -
          3 * (2 * p * (1 - p)) * (2 * q * (1 - q))) := by
  have hp0 : 0 ≤ 2 * p * (1 - p) :=
    mul_nonneg (mul_nonneg (by norm_num) hp.1) (sub_nonneg.mpr hp.2)
  have hq0 : 0 ≤ 2 * q * (1 - q) :=
    mul_nonneg (mul_nonneg (by norm_num) hq.1) (sub_nonneg.mpr hq.2)
  have hp1 : 2 * p * (1 - p) ≤ 1 / 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hq1 : 2 * q * (1 - q) ≤ 1 / 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hd : 0 < 2 * p * (1 - p) + 2 * q * (1 - q) -
      3 * (2 * p * (1 - p)) * (2 * q * (1 - q)) := by
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hq1),
      mul_nonneg hq0 (sub_nonneg.mpr hp1)]
  refine ⟨by rw [genetic_formula]; exact mul_pos (sq_pos_of_ne_zero ha) hd, ?_⟩
  rw [additiveFraction, additive_formula, genetic_formula]
  let hpv := 2 * p * (1 - p)
  let hqv := 2 * q * (1 - q)
  change a ^ 2 * (hpv + hqv - 4 * hpv * hqv) /
    (a ^ 2 * (hpv + hqv - 3 * hpv * hqv)) =
    1 - hpv * hqv / (hpv + hqv - 3 * hpv * hqv)
  have hd' : hpv + hqv - 3 * hpv * hqv ≠ 0 := ne_of_gt hd
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 ha), ← div_self hd', ← sub_div]
  congr 1
  ring

private theorem fixation (a r x : ℝ) (ha : a ≠ 0)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hx : x = 0 ∨ x = 1) :
    Tendsto (fun p => additiveFraction a p r) (𝓝[Set.Ioo (0 : ℝ) 1] x) (𝓝 1) := by
  let H := fun p : ℝ => 2 * p * (1 - p)
  have hH : Continuous H :=
    (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
  have hxH : H x = 0 := by rcases hx with rfl | rfl <;> norm_num [H]
  have hrH : 0 ≤ H r := by
    exact mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr hr.2)
  have heq : ∀ p ∈ Set.Ioo (0 : ℝ) 1, additiveFraction a p r =
      1 - H p * H r / (H p + H r - 3 * H p * H r) := by
    intro p hp
    exact (fraction_formula a p r ha ⟨hp.1.le, hp.2.le⟩ hr
      (by have hpH : 0 < H p :=
            mul_pos (mul_pos two_pos hp.1) (sub_pos.mpr hp.2)
          exact lt_of_lt_of_le hpH (le_add_of_nonneg_right hrH))).2
  by_cases hr0 : H r = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [heq p hp, hr0]
  · have hd : H x + H r - 3 * H x * H r ≠ 0 := by simpa [hxH] using hr0
    have hc : ContinuousAt (fun p => 1 - H p * H r /
        (H p + H r - 3 * H p * H r)) x :=
      continuousAt_const.sub ((hH.continuousAt.mul continuousAt_const).div
        ((hH.continuousAt.add continuousAt_const).sub
          ((continuousAt_const.mul hH.continuousAt).mul continuousAt_const)) hd)
    have ht : Tendsto (fun p => 1 - H p * H r /
        (H p + H r - 3 * H p * H r)) (𝓝[Set.Ioo (0 : ℝ) 1] x) (𝓝 1) := by
      simpa [hxH] using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (heq p hp).symm

private theorem fraction_symm (a p q : ℝ) :
    additiveFraction a p q = additiveFraction a q p := by
  simp only [additiveFraction, additive_formula, genetic_formula]
  congr 1 <;> ring

private theorem joint_affine (E : (ℝ → ℝ) → ℝ) (m c k : ℝ)
    (hE : ∀ u v : ℝ, E (fun p => u + v * (2 * p * (1 - p))) = u + v * m) :
    jointExpectation E (fun p q => c *
      (2 * p * (1 - p) + 2 * q * (1 - q) -
        k * (2 * p * (1 - p)) * (2 * q * (1 - q)))) = c * (2 * m - k * m ^ 2) ∧
    jointExpectation E (fun p q => c * (2 * p * (1 - p)) * (2 * q * (1 - q))) =
      c * m ^ 2 := by
  have h1 : ∀ p : ℝ, E (fun q => c *
      (2 * p * (1 - p) + 2 * q * (1 - q) -
        k * (2 * p * (1 - p)) * (2 * q * (1 - q)))) =
      c * (2 * p * (1 - p)) + (c - c * k * (2 * p * (1 - p))) * m := by
    intro p
    convert hE (c * (2 * p * (1 - p))) (c - c * k * (2 * p * (1 - p))) using 2
    funext q
    ring
  constructor
  · simp only [jointExpectation, h1]
    calc
      _ = E (fun p => c * m + (c - c * k * m) * (2 * p * (1 - p))) := by
        congr 1; funext p; ring
      _ = _ := by rw [hE]; ring
  · have h2 : ∀ p : ℝ, E (fun q => c * (2 * p * (1 - p)) *
        (2 * q * (1 - q))) = c * (2 * p * (1 - p)) * m := by
      intro p
      simpa only [zero_add] using hE 0 (c * (2 * p * (1 - p)))
    simp only [jointExpectation, h2]
    calc
      _ = E (fun p => 0 + (c * m) * (2 * p * (1 - p))) := by
        congr 1; funext p; ring
      _ = _ := by rw [hE]; ring

private theorem uniform_affine (u v : ℝ) :
    uniformExpectation (fun p => u + v * (2 * p * (1 - p))) = u + v / 3 := by
  have hi : IntervalIntegrable (fun p : ℝ => v * (2 * p * (1 - p)))
      MeasureTheory.volume (0 : ℝ) 1 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have h := (WantedExt.Biology.ExpectedAdditiveFractionWanted.expectedAdditiveFraction_eq
    1 0 (by norm_num)).1
  have hH : uniformExpectation (fun p => 2 * p * (1 - p)) = 1 / 3 := by
    simpa [addVar_biallelic] using h
  simp only [uniformExpectation] at hH ⊢
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1) hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hH]
  simp only [sub_zero, one_smul]
  ring

private theorem neutral_nonzero (N : ℕ) (hN : 1 < N) : neutralNormalizer N ≠ 0 := by
  have hn := ((WantedExt.Biology.ExpectedAdditiveFractionWanted.expectedAdditiveFraction_eq
    1 0 (by norm_num)).2.2.2.1 N hN).2.2
  intro hk
  simp [WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralExpectation,
    WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralDensity, hk] at hn

private theorem neutral_affine (N : ℕ) (hN : 1 < N) (u v : ℝ) :
    neutralExpectation N (fun p => u + v * (2 * p * (1 - p))) =
      u + v * ((1 - 1 / (N : ℝ)) / neutralNormalizer N) := by
  let ε := WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralCutoff N
  let K := neutralNormalizer N
  let D := WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralDensity N
  have hbase := (WantedExt.Biology.ExpectedAdditiveFractionWanted.expectedAdditiveFraction_eq
    1 0 (by norm_num)).2.2.2.1 N hN
  have hn : neutralExpectation N (fun _ => 1) = 1 := hbase.2.2
  have hK : K ≠ 0 := neutral_nonzero N hN
  have hNc : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε : 0 < ε ∧ ε < 1 / 2 := by
    dsimp [ε, WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralCutoff]
    constructor
    · positivity
    · apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).2
      linarith
  have hle : ε ≤ 1 - ε := by linarith [hε.2]
  have heq : Set.EqOn (fun p => (2 * p * (1 - p)) * D p)
      (fun _ => 1 / K) (Set.uIcc ε (1 - ε)) := by
    intro p hp
    rw [Set.uIcc_of_le hle] at hp
    have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le hε.1 hp.1)
    have hp1 : 1 - p ≠ 0 := ne_of_gt (by linarith [hp.2, hε.1])
    dsimp [D, WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralDensity, K]
    field_simp
  have hiH : IntervalIntegrable (fun p => (2 * p * (1 - p)) * D p)
      MeasureTheory.volume ε (1 - ε) :=
    hbase.2.1.continuousOn_mul
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
  have hH : neutralExpectation N (fun p => 2 * p * (1 - p)) =
      (1 - 1 / (N : ℝ)) / K := by
    unfold WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralExpectation
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    dsimp [ε, WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralCutoff]
    ring
  have hfun : Set.EqOn (fun p => (u + v * (2 * p * (1 - p))) * D p)
      (fun p => u * D p + v * ((2 * p * (1 - p)) * D p))
      (Set.uIcc ε (1 - ε)) := by
    intro p _
    ring
  unfold WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralExpectation
  rw [intervalIntegral.integral_congr hfun,
    intervalIntegral.integral_add (hbase.2.1.const_mul u) (hiH.const_mul v),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [WantedExt.Biology.ExpectedAdditiveFractionWanted.neutralExpectation,
    one_mul] at hn hH
  rw [hn, hH, mul_one]

private theorem expected_formulas (E : (ℝ → ℝ) → ℝ) (m a : ℝ)
    (hE : ∀ u v : ℝ, E (fun p => u + v * (2 * p * (1 - p))) = u + v * m) :
    jointExpectation E (additiveVariance a) = a ^ 2 * (2 * m - 4 * m ^ 2) ∧
    jointExpectation E (interactionVariance a) = a ^ 2 * m ^ 2 ∧
    jointExpectation E (geneticVariance a) = a ^ 2 * (2 * m - 3 * m ^ 2) := by
  have ha := joint_affine E m (a ^ 2) 4 hE
  have hg := joint_affine E m (a ^ 2) 3 hE
  simpa only [jointExpectation, additive_formula, interaction_formula, genetic_formula]
    using And.intro ha.1 (And.intro ha.2 hg.1)

private theorem expected_ratio (E : (ℝ → ℝ) → ℝ) (m a : ℝ)
    (ha : a ≠ 0) (hm : m ≠ 0)
    (hE : ∀ u v : ℝ, E (fun p => u + v * (2 * p * (1 - p))) = u + v * m) :
    expectedAdditiveFraction E a = (2 - 4 * m) / (2 - 3 * m) := by
  have h := expected_formulas E m a hE
  rw [expectedAdditiveFraction, h.1, h.2.2]
  have hnum : a ^ 2 * (2 * m - 4 * m ^ 2) = (a ^ 2 * m) * (2 - 4 * m) := by ring
  have hden : a ^ 2 * (2 * m - 3 * m ^ 2) = (a ^ 2 * m) * (2 - 3 * m) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 ha) hm)]

private theorem neutral_limits (a : ℝ)
    (hexact : ∀ N : ℕ, 1 < N → expectedAdditiveFraction (neutralExpectation N) a =
      (2 - 4 * (1 - 1 / (N : ℝ)) / neutralNormalizer N) /
        (2 - 3 * (1 - 1 / (N : ℝ)) / neutralNormalizer N)) :
    Tendsto (fun N : ℕ => neutralNormalizer N *
      (expectedAdditiveFraction (neutralExpectation N) a -
        (2 - 4 / neutralNormalizer N) / (2 - 3 / neutralNormalizer N)))
      atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a)
      atTop (𝓝 (1 : ℝ)) := by
  have hnorm := (WantedExt.Biology.ExpectedAdditiveFractionWanted.expectedAdditiveFraction_eq
    1 0 (by norm_num)).2.2.2.2.1
  have hlog : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hK : Tendsto neutralNormalizer atTop atTop := by
    apply (hlog.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hnorm).congr'
    filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with N hN
    exact mul_div_cancel₀ _ (ne_of_gt hN)
  have hiK : Tendsto (fun N => (neutralNormalizer N)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hK
  have hiN : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_div, sub_zero] using tendsto_const_nhds.sub hiN
  have hm : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) / neutralNormalizer N)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero] using ht.mul hiK
  have hd : Tendsto (fun N : ℕ => 2 - 3 * (1 - 1 / (N : ℝ)) / neutralNormalizer N)
      atTop (𝓝 (2 : ℝ)) := by
    simpa only [mul_zero, sub_zero, mul_div_assoc] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hm)
  have hd' : Tendsto (fun N : ℕ => 2 - 3 / neutralNormalizer N)
      atTop (𝓝 (2 : ℝ)) := by
    simpa only [mul_zero, sub_zero, div_eq_mul_inv] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hiK)
  have hr : Tendsto (fun N : ℕ =>
      (2 - 4 * (1 - 1 / (N : ℝ)) / neutralNormalizer N) /
        (2 - 3 * (1 - 1 / (N : ℝ)) / neutralNormalizer N)) atTop (𝓝 (1 : ℝ)) := by
    have hn : Tendsto (fun N : ℕ => 2 - 4 * (1 - 1 / (N : ℝ)) / neutralNormalizer N)
        atTop (𝓝 (2 : ℝ)) := by
      simpa only [mul_zero, sub_zero, mul_div_assoc] using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hm)
    convert hn.div hd (by norm_num) using 1
    norm_num
  constructor
  · have he : Tendsto (fun N : ℕ => (2 * (N : ℝ)⁻¹) /
        ((2 - 3 * (1 - 1 / (N : ℝ)) / neutralNormalizer N) *
          (2 - 3 / neutralNormalizer N))) atTop (𝓝 (0 : ℝ)) := by
      convert (tendsto_const_nhds.mul hiN).div (hd.mul hd')
        (by norm_num : (2 : ℝ) * 2 ≠ 0) using 1
      norm_num
    apply he.congr'
    filter_upwards [eventually_gt_atTop 1, hd.eventually_ne (by norm_num : (2 : ℝ) ≠ 0),
      hd'.eventually_ne (by norm_num : (2 : ℝ) ≠ 0)] with N hN hdN hdN'
    rw [hexact N hN]
    have hKN := neutral_nonzero N hN
    rw [div_sub_div _ _ hdN hdN', ← mul_div_assoc]
    congr 1
    field_simp [hKN]
    ring
  · apply hr.congr'
    filter_upwards [eventually_gt_atTop 1] with N hN
    exact (hexact N hN).symm

private theorem fraction_scale (a p q : ℝ) (ha : a ≠ 0) :
    additiveFraction a p q = additiveFraction 1 p q := by
  simp only [additiveFraction, additive_formula, genetic_formula, one_pow, one_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ha)

/-- Two unlinked biallelic loci in linkage equilibrium and Hardy–Weinberg proportions,
with genotypic value `G = a(1 + x_B x_C)`. For `H_p = 2p(1-p)` and `H_q = 2q(1-q)`,
the mean is `2a[pq + (1-p)(1-q)]`, and the additive, additive-by-additive and total
variances are `a²(H_p + H_q - 4H_pH_q)`, `a²H_pH_q` and
`a²(H_p + H_q - 3H_pH_q)`. The additive variance uses the existing single-locus
Fisher decomposition for each marginal obtained by averaging `G` over the other locus.
The interaction variance is the weighted mean square of `G` after subtracting its mean
and both centered marginal values.

Nonzero `a` and positive heterozygosity at some locus ensure the pointwise fraction
is meaningful. At `p = q = 1/2` all variance is epistatic; the fraction tends to one
as either frequency approaches either fixation endpoint, with the other frequency fixed
in `[0, 1]`. Exact fractions at equal frequencies `0.1, 0.2, 0.3, 0.4` round to
`0.88, 0.69, 0.43, 0.14`. Independent uniform averaging gives expected additive and
interaction variances `2a²/9` and `a²/9`, and ratio of expectations `2/3`.

For the normalized neutral density truncated at `ε = 1/(2N)`, put
`K = log((1-ε)/ε)` and `t = 1 - 1/N`. The exact ratio is
`(2 - 4t/K)/(2 - 3t/K)`. The source's `(2 - 4/K)/(2 - 3/K)` drops the cutoff
correction: the difference is negligible even after multiplication by `K` as `N → ∞`.
Also `K ~ log(2N)` and the ratio tends to one. All fixation limits are from `(0, 1)`.
No unproved one-locus wanted proposition is assumed.

Source: W. G. Hill, M. E. Goddard and P. M. Visscher, "Data and theory point to mainly
additive genetic variance for complex traits", PLoS Genetics 4 (2008), e1000008,
Theory ("Additive × Additive Model") and Results ("Two Locus Additive × Additive Model"),
https://doi.org/10.1371/journal.pgen.1000008. -/
public theorem additiveByAdditiveEpistasis_eq (a : ℝ) (hvariation : a ≠ 0) :
    (∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      let Hp := 2 * p * (1 - p)
      let Hq := 2 * q * (1 - q)
      meanValue (haplotypeFreq p q) (epistaticValue a) =
        2 * a * (p * q + (1 - p) * (1 - q)) ∧
      additiveVariance a p q = a ^ 2 * (Hp + Hq - 4 * Hp * Hq) ∧
      interactionVariance a p q = a ^ 2 * Hp * Hq ∧
      geneticVariance a p q = a ^ 2 * (Hp + Hq - 3 * Hp * Hq) ∧
      geneticVariance a p q = additiveVariance a p q + interactionVariance a p q ∧
      (0 < Hp + Hq →
        0 < geneticVariance a p q ∧
        additiveFraction a p q = 1 - Hp * Hq / (Hp + Hq - 3 * Hp * Hq))) ∧
    (additiveFraction a (1 / 2) (1 / 2) = 0 ∧
      interactionVariance a (1 / 2) (1 / 2) = geneticVariance a (1 / 2) (1 / 2)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun p => additiveFraction a p r) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (fun p => additiveFraction a p r) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) ∧
      Tendsto (fun q => additiveFraction a r q) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) ∧
      Tendsto (fun q => additiveFraction a r q) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1)) ∧
    additiveFraction a (1 / 10) (1 / 10) = 64 / 73 ∧
    additiveFraction a (1 / 5) (1 / 5) = 9 / 13 ∧
    additiveFraction a (3 / 10) (3 / 10) = 16 / 37 ∧
    additiveFraction a (2 / 5) (2 / 5) = 1 / 7 ∧
    jointExpectation uniformExpectation (additiveVariance a) = 2 * a ^ 2 / 9 ∧
    jointExpectation uniformExpectation (interactionVariance a) = a ^ 2 / 9 ∧
    jointExpectation uniformExpectation (geneticVariance a) = a ^ 2 / 3 ∧
    expectedAdditiveFraction uniformExpectation a = 2 / 3 ∧
    (∀ N : ℕ, 1 < N →
      let K := neutralNormalizer N
      let t := 1 - 1 / (N : ℝ)
      jointExpectation (neutralExpectation N) (additiveVariance a) =
        a ^ 2 * (2 * t / K - 4 * (t / K) ^ 2) ∧
      jointExpectation (neutralExpectation N) (interactionVariance a) =
        a ^ 2 * (t / K) ^ 2 ∧
      jointExpectation (neutralExpectation N) (geneticVariance a) =
        a ^ 2 * (2 * t / K - 3 * (t / K) ^ 2) ∧
      expectedAdditiveFraction (neutralExpectation N) a =
        (2 - 4 * t / K) / (2 - 3 * t / K)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N / Real.log (2 * (N : ℝ)))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun N : ℕ => neutralNormalizer N *
      (expectedAdditiveFraction (neutralExpectation N) a -
        (2 - 4 / neutralNormalizer N) / (2 - 3 / neutralNormalizer N)))
      atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun N : ℕ => expectedAdditiveFraction (neutralExpectation N) a)
      atTop (𝓝 (1 : ℝ))
    := by
  have hu : ∀ u v : ℝ, uniformExpectation (fun p => u + v * (2 * p * (1 - p))) =
      u + v * (1 / 3) := by
    intro u v
    simpa only [mul_one_div] using uniform_affine u v
  have huv := expected_formulas uniformExpectation (1 / 3) a hu
  have hur := expected_ratio uniformExpectation (1 / 3) a hvariation (by norm_num) hu
  have hn : ∀ N : ℕ, 1 < N →
      let K := neutralNormalizer N
      let t := 1 - 1 / (N : ℝ)
      jointExpectation (neutralExpectation N) (additiveVariance a) =
        a ^ 2 * (2 * t / K - 4 * (t / K) ^ 2) ∧
      jointExpectation (neutralExpectation N) (interactionVariance a) =
        a ^ 2 * (t / K) ^ 2 ∧
      jointExpectation (neutralExpectation N) (geneticVariance a) =
        a ^ 2 * (2 * t / K - 3 * (t / K) ^ 2) ∧
      expectedAdditiveFraction (neutralExpectation N) a =
        (2 - 4 * t / K) / (2 - 3 * t / K) := by
    intro N hN
    have hE := neutral_affine N hN
    have hNc : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have ht : 0 < 1 - 1 / (N : ℝ) :=
      sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < (N : ℝ))).2 hNc)
    have hm : (1 - 1 / (N : ℝ)) / neutralNormalizer N ≠ 0 :=
      div_ne_zero (ne_of_gt ht) (neutral_nonzero N hN)
    have hv := expected_formulas (neutralExpectation N)
      ((1 - 1 / (N : ℝ)) / neutralNormalizer N) a hE
    have hr := expected_ratio (neutralExpectation N)
      ((1 - 1 / (N : ℝ)) / neutralNormalizer N) a hvariation hm hE
    simpa only [mul_div_assoc] using
      And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2 hr))
  have hl := neutral_limits a (fun N hN => (hn N hN).2.2.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hn, ?_, hl.1, hl.2⟩
  · intro p q hp hq
    refine ⟨mean_formula a p q, additive_formula a p q, interaction_formula a p q,
      genetic_formula a p q, ?_, fraction_formula a p q hvariation hp hq⟩
    rw [genetic_formula, additive_formula, interaction_formula]
    ring
  · constructor
    · rw [fraction_scale a _ _ hvariation]
      norm_num [additiveFraction, additive_formula, genetic_formula]
    · norm_num [interaction_formula, genetic_formula]
      ring
  · intro r hr
    have h0 := fixation a r 0 hvariation hr (Or.inl rfl)
    have h1 := fixation a r 1 hvariation hr (Or.inr rfl)
    exact ⟨h0, h1, by simpa only [fraction_symm a r] using h0,
      by simpa only [fraction_symm a r] using h1⟩
  · rw [fraction_scale a _ _ hvariation]
    norm_num [additiveFraction, additive_formula, genetic_formula]
  · rw [fraction_scale a _ _ hvariation]
    norm_num [additiveFraction, additive_formula, genetic_formula]
  · rw [fraction_scale a _ _ hvariation]
    norm_num [additiveFraction, additive_formula, genetic_formula]
  · rw [fraction_scale a _ _ hvariation]
    norm_num [additiveFraction, additive_formula, genetic_formula]
  · convert huv.1 using 1; ring
  · convert huv.2.1 using 1; ring
  · convert huv.2.2 using 1; ring
  · norm_num at hur ⊢
    exact hur
  · exact (WantedExt.Biology.ExpectedAdditiveFractionWanted.expectedAdditiveFraction_eq
      1 0 (by norm_num)).2.2.2.2.1

end WantedExt.Biology.AdditiveByAdditiveEpistasisWanted
