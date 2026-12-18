/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PosteriorGeneticLiability
public import Domains.Biology.StatisticalGenetics.AssociationTests.CochranArmitage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# LT-FH association statistic

The definitions
`WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted.ltFhStat`,
`WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted.ltFhPValue`,
`WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted.nullProfileLogLikelihood`,
`WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted.regressionScoreStat` and
`WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted.statusOnlyConfiguration`
describe the statistic, reference tail, regression score and offspring-only observation.

## Main results

`WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted.ltFhStat_score_test_reduction`
states the regression identity, affine invariance, status-only reduction and asymptotic
calibration under the hypotheses in its statement.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price,
“Liability threshold modeling of case-control status and family history of disease increases
association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”,
“Simulations”) and Methods (“LT-FH association statistic”),
https://doi.org/10.1038/s41588-020-0613-6.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted

open MeasureTheory ProbabilityTheory Filter Finset
open MathlibExt.Probability.Statistics.SampleCorrelation
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
open scoped Topology ENNReal

/-- The LT-FH statistic `N r²`: `N` times the squared sample correlation (`sampleCorrSq`)
of the genotype scores `g` and the posterior mean genetic liabilities `ε` of the first `N`
individuals. -/
noncomputable def ltFhStat (g ε : ℕ → ℝ) (N : ℕ) : ℝ :=
  N * sampleCorrSq g ε N

/-- The LT-FH p-value: the probability that a chi-square variable with one degree of freedom
exceeds the LT-FH statistic `ltFhStat g ε N`. -/
noncomputable def ltFhPValue (g ε : ℕ → ℝ) (N : ℕ) : ℝ≥0∞ :=
  chiSquareSurvival 1 (ltFhStat g ε N)

/-- Gaussian regression log likelihood with the intercept profiled as
`mean(ε) - β mean(g)` and the variance held at its null maximum-likelihood estimate.
The phenotype is continuous; no Gaussian sampling assumption is needed for the algebraic
score-statistic identity. A statistical interpretation requires positive sample variances. -/
noncomputable def nullProfileLogLikelihood (g ε : ℕ → ℝ) (N : ℕ) (β : ℝ) : ℝ :=
  let σ2 := sampleMean (fun m => (ε m - sampleMean ε N) ^ 2) N;
  -(N : ℝ) / 2 * Real.log (2 * Real.pi * σ2) -
    (∑ m ∈ range N, ((ε m - sampleMean ε N) - β * (g m - sampleMean g N)) ^ 2) /
      (2 * σ2)

/-- The Gaussian regression score statistic `U² / I`, evaluated under the zero-slope null,
using the derivative and negative second derivative of the profiled log likelihood. -/
noncomputable def regressionScoreStat (g ε : ℕ → ℝ) (N : ℕ) : ℝ :=
  (deriv (nullProfileLogLikelihood g ε N) 0) ^ 2 /
    (-deriv (deriv (nullProfileLogLikelihood g ε N)) 0)

/-- Observe the offspring's case status and omit all family-history observations. -/
def statusOnlyConfiguration (n : ℕ) (z : Bool) : StatusConfiguration n :=
  (fun i => if i = 0 then some z else none, none)

private theorem mean_linear (f k : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    sampleMean (fun m => a * f m + b * k m) N =
      a * sampleMean f N + b * sampleMean k N := by
  simp only [sampleMean, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

private theorem mean_const (N : ℕ) (hN : 0 < N) (a : ℝ) :
    sampleMean (fun _ => a) N = a := by
  simp [sampleMean, ne_of_gt hN]

private theorem mean_affine (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (a b : ℝ) :
    sampleMean (fun m => a + b * f m) N = a + b * sampleMean f N := by
  simpa [mean_const N hN] using mean_linear (fun _ => a) f N 1 b

private theorem centered_product (f k : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    sampleMean (fun m => (f m - sampleMean f N) * (k m - sampleMean k N)) N =
      sampleMean (fun m => f m * k m) N - sampleMean k N * sampleMean f N := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  simp only [sampleMean]
  simp_rw [sub_mul, mul_sub]
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp [hn]
  ring

private theorem centered_square (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    sampleMean (fun m => (f m - sampleMean f N) ^ 2) N =
      sampleMean (fun m => f m ^ 2) N - sampleMean f N ^ 2 := by
  simpa only [pow_two] using centered_product f f N hN

private theorem corr_affine (g ε : ℕ → ℝ) (N : ℕ) (a b : ℝ) (hb : b ≠ 0) :
    sampleCorrSq g (fun m => a + b * ε m) N = sampleCorrSq g ε N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sampleCorrSq, sampleMean]
  have hm := mean_affine ε N hN a b
  have hc : sampleMean (fun m => g m * (a + b * ε m)) N =
      a * sampleMean g N + b * sampleMean (fun m => g m * ε m) N := by
    convert mean_linear g (fun m => g m * ε m) N a b using 2
    funext m
    ring
  have hs : sampleMean (fun m => (a + b * ε m) ^ 2) N =
      a ^ 2 + 2 * a * b * sampleMean ε N +
        b ^ 2 * sampleMean (fun m => ε m ^ 2) N := by
    have he : (fun m => (a + b * ε m) ^ 2) =
        (fun m => 1 * (a ^ 2 + (2 * a * b) * ε m) + b ^ 2 * ε m ^ 2) := by
      funext m
      ring
    rw [he, mean_linear, mean_affine ε N hN]
    ring
  unfold sampleCorrSq
  rw [hm, hc, hs]
  have hnum : (a * sampleMean g N + b * sampleMean (fun m => g m * ε m) N -
      (a + b * sampleMean ε N) * sampleMean g N) ^ 2 =
      b ^ 2 * (sampleMean (fun m => g m * ε m) N -
        sampleMean ε N * sampleMean g N) ^ 2 := by ring
  have hden : a ^ 2 + 2 * a * b * sampleMean ε N +
      b ^ 2 * sampleMean (fun m => ε m ^ 2) N - (a + b * sampleMean ε N) ^ 2 =
      b ^ 2 * (sampleMean (fun m => ε m ^ 2) N - sampleMean ε N ^ 2) := by ring
  rw [hnum, hden, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hb)]

private theorem profile_derivative (g ε : ℕ → ℝ) (N : ℕ) (β : ℝ) :
    HasDerivAt (nullProfileLogLikelihood g ε N)
      (((∑ m ∈ range N, (ε m - sampleMean ε N) * (g m - sampleMean g N)) -
        β * (∑ m ∈ range N, (g m - sampleMean g N) ^ 2)) /
          sampleMean (fun m => (ε m - sampleMean ε N) ^ 2) N) β := by
  let σ2 := sampleMean (fun m => (ε m - sampleMean ε N) ^ 2) N
  have h (m : ℕ) : HasDerivAt
      (fun β : ℝ => ((ε m - sampleMean ε N) - β * (g m - sampleMean g N)) ^ 2)
      (2 * ((ε m - sampleMean ε N) - β * (g m - sampleMean g N)) *
        (-(g m - sampleMean g N))) β := by
    simpa using ((hasDerivAt_const β (ε m - sampleMean ε N)).fun_sub
      ((hasDerivAt_id β).mul_const (g m - sampleMean g N))).fun_pow 2
  have hd := (hasDerivAt_const β (-(N : ℝ) / 2 * Real.log (2 * Real.pi * σ2))).sub
    ((HasDerivAt.fun_sum (fun m (_ : m ∈ range N) => h m)).div_const (2 * σ2))
  convert hd using 1
  · rfl
  · simp only [zero_sub]
    have he : (∑ m ∈ range N, 2 * ((ε m - sampleMean ε N) -
        β * (g m - sampleMean g N)) * (-(g m - sampleMean g N))) =
        -2 * ((∑ m ∈ range N, (ε m - sampleMean ε N) * (g m - sampleMean g N)) -
          β * ∑ m ∈ range N, (g m - sampleMean g N) ^ 2) := by
      simp only [mul_sub, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro m _
      ring
    rw [he]
    dsimp [σ2]
    ring

private theorem regression_identity (g ε : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hg : 0 < sampleMean (fun m => g m ^ 2) N - sampleMean g N ^ 2)
    (hε : 0 < sampleMean (fun m => ε m ^ 2) N - sampleMean ε N ^ 2) :
    ltFhStat g ε N = regressionScoreStat g ε N := by
  let σ2 := sampleMean (fun m => (ε m - sampleMean ε N) ^ 2) N
  let C := ∑ m ∈ range N, (ε m - sampleMean ε N) * (g m - sampleMean g N)
  let V := ∑ m ∈ range N, (g m - sampleMean g N) ^ 2
  have hd : deriv (nullProfileLogLikelihood g ε N) = fun β => (C - β * V) / σ2 := by
    funext β
    exact (profile_derivative g ε N β).deriv
  have hdd : deriv (deriv (nullProfileLogLikelihood g ε N)) 0 = -V / σ2 := by
    rw [hd]
    simp
  have hσ : σ2 = sampleMean (fun m => ε m ^ 2) N - sampleMean ε N ^ 2 :=
    centered_square ε N hN
  have hC : C / N = sampleMean (fun m => g m * ε m) N -
      sampleMean ε N * sampleMean g N := by
    simpa [C, sampleMean, mul_comm] using centered_product ε g N hN
  have hV : V / N = sampleMean (fun m => g m ^ 2) N - sampleMean g N ^ 2 :=
    centered_square g N hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hσn : σ2 ≠ 0 := hσ ▸ ne_of_gt hε
  have hVn : V ≠ 0 := by
    intro hv
    rw [hv, zero_div] at hV
    exact (ne_of_gt hg) hV.symm
  unfold ltFhStat sampleCorrSq regressionScoreStat
  rw [hdd, hd]
  change (N : ℝ) * _ = ((C - 0 * V) / σ2) ^ 2 / (-(-V / σ2))
  rw [← hσ, ← hC, ← hV]
  field_simp [hn, hσn, hVn]
  ring

private theorem family_psd (n : ℕ) (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    (familyCovariance n h).PosSemidef := by
  let c : Fin (n + 4) → ℝ := fun i => if i.val = 1 ∨ 4 ≤ i.val then 1 else 0
  let p : Fin (n + 4) → ℝ := fun i => if i.val = 2 then 1 else h / 2 * c i
  let q : Fin (n + 4) → ℝ := fun i => if i.val = 3 then 1 else h / 2 * c i
  let d : Fin (n + 4) → ℝ := fun i =>
    if i.val = 0 then 1 - h else if i.val = 1 then h / 2 else
      if 4 ≤ i.val then 1 - h / 2 else 0
  have hd : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal (by
    intro i
    dsimp [d]
    split_ifs <;> linarith)
  have hp := Matrix.posSemidef_vecMulVec_self_star p
  have hq := Matrix.posSemidef_vecMulVec_self_star q
  have hc := (Matrix.posSemidef_vecMulVec_self_star c).smul
    (by positivity : 0 ≤ h * (1 - h) / 2)
  have split (i : Fin (n + 4)) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨
      i.val = 3 ∨ 4 ≤ i.val := by omega
  have he : familyCovariance n h = Matrix.diagonal d +
      Matrix.vecMulVec p (star p) + Matrix.vecMulVec q (star q) +
        (h * (1 - h) / 2) • Matrix.vecMulVec c (star c) := by
    clear hd hp hq hc hh hh1
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [familyCovariance, ↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
      dsimp [d, p, q, c]
      rcases split i with hi | hi | hi | hi | hi <;>
        simp_all only [Fin.val_eq_zero_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
          OfNat.zero_ne_ofNat, zero_ne_one, nonpos_iff_eq_zero, OfNat.ofNat_ne_zero,
          or_self, mul_zero, add_zero, one_ne_zero, OfNat.one_ne_ofNat,
          Nat.not_ofNat_le_one, or_false, mul_one, OfNat.ofNat_ne_one, Nat.reduceLeDiff,
          zero_add, Nat.reduceEqDiff, Nat.succ_ne_self, or_true, mul_ite] <;>
          (try split_ifs) <;>
          first | (simp only [Fin.ext_iff, Fin.val_zero] at *; omega) | ring
    · have hval : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simp only [familyCovariance, hij, ↓reduceIte, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply, Matrix.smul_apply,
        star_trivial, smul_eq_mul]
      dsimp [p, q, c]
      rcases split i with hi | hi | hi | hi | hi <;>
        rcases split j with hj | hj | hj | hj | hj <;>
        simp_all only [Fin.val_eq_zero_iff, ne_eq, not_true_eq_false, zero_ne_one,
          not_false_eq_true, Fin.coe_ofNat_eq_mod, Nat.zero_mod, one_ne_zero, or_false,
          ↓reduceIte, OfNat.zero_ne_ofNat, nonpos_iff_eq_zero, OfNat.ofNat_ne_zero,
          or_self, mul_zero, OfNat.one_ne_ofNat, Nat.not_ofNat_le_one, mul_one, zero_mul,
          add_zero, Nat.reduceEqDiff, OfNat.ofNat_ne_one, Nat.reduceLeDiff,
          Nat.succ_ne_self, true_or, or_true, mul_ite, ite_self, and_self, and_true,
          zero_add, false_or, false_and, and_false, one_mul, true_and, ite_mul] <;>
          split_ifs <;>
          first | (simp only [Fin.ext_iff, Fin.val_zero] at *; omega) | ring
  rw [he]
  exact ((hd.add hp).add hq).add hc

private theorem status_event (n : ℕ) (t : ℝ) (z : Bool) :
    statusEvent n t (statusOnlyConfiguration n z) =
      if z then {x | t ≤ x 0 + x 1} else {x | x 0 + x 1 < t} := by
  cases z <;> ext x <;> simp only [Bool.false_eq_true, ↓reduceIte, statusEvent,
    statusOnlyConfiguration, Set.mem_ofPred_eq]
  · constructor
    · intro hx
      simpa [familyLiability, caseInd, Set.indicator_apply, not_le] using hx.1 0
    · intro hx
      refine ⟨?_, trivial⟩
      intro i
      by_cases hi : i = 0
      · subst i
        simpa [familyLiability, caseInd, Set.indicator_apply, not_le] using hx
      · simp [hi]
  · constructor
    · intro hx
      simpa [familyLiability, caseInd, Set.indicator_apply] using hx.1 0
    · intro hx
      refine ⟨?_, trivial⟩
      intro i
      by_cases hi : i = 0
      · subst i
        simpa [familyLiability, caseInd, Set.indicator_apply] using hx
      · simp [hi]

private theorem family_moments (n : ℕ) (h : ℝ) (hh : 0 < h) (hh1 : h < 1) :
    HasGaussianLaw (fun x : FamilySpace n => (x 1, x 0 + x 1)) (familyLaw n h) ∧
    HasLaw (fun x : FamilySpace n => x 0 + x 1) (gaussianReal 0 1) (familyLaw n h) ∧
    (∫ x : FamilySpace n, x 1 ∂familyLaw n h) = 0 ∧
    cov[fun x : FamilySpace n => x 1, fun x => x 0 + x 1; familyLaw n h] = h := by
  have hpsd := family_psd n h hh hh1
  let μ := familyLaw n h
  have : IsGaussian μ := by dsimp [μ, familyLaw]; infer_instance
  have : IsProbabilityMeasure μ := by dsimp [μ, familyLaw]; infer_instance
  have hGaussian : HasGaussianLaw (id : FamilySpace n → FamilySpace n) μ :=
    IsGaussian.hasGaussianLaw_id
  let T : FamilySpace n →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 1).prod (EuclideanSpace.proj 0 + EuclideanSpace.proj 1)
  have hGL : HasGaussianLaw (fun x : FamilySpace n => (x 1, x 0 + x 1)) μ := by
    exact (hGaussian.map_fun T).congr (ae_of_all _ fun x => by simp [T])
  have heval (i : Fin (n + 4)) : HasLaw (fun x : FamilySpace n => x i)
      (gaussianReal 0 ((familyCovariance n h) i i).toNNReal) μ := by
    refine ⟨by fun_prop, ?_⟩
    simpa [μ, familyLaw] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : FamilySpace n)) hpsd (i := i)).map_eq
  have hm (i : Fin (n + 4)) : (∫ x : FamilySpace n, x i ∂μ) = 0 := by
    simpa using (heval i).integral_eq
  have hv (i : Fin (n + 4)) : Var[fun x : FamilySpace n => x i; μ] =
      familyCovariance n h i i := variance_eval_multivariateGaussian hpsd i
  have hc (i j : Fin (n + 4)) : cov[fun x : FamilySpace n => x i,
      fun x => x j; μ] = familyCovariance n h i j :=
    covariance_eval_multivariateGaussian hpsd i j
  have h0 := (heval 0).hasGaussianLaw.memLp_two
  have h1 := (heval 1).hasGaussianLaw.memLp_two
  have hmL : (∫ x : FamilySpace n, x 0 + x 1 ∂μ) = 0 := by
    rw [integral_add (h0.integrable (by norm_num)) (h1.integrable (by norm_num)), hm, hm, zero_add]
  have hvL : Var[fun x : FamilySpace n => x 0 + x 1; μ] = 1 := by
    rw [show (fun x : FamilySpace n => x 0 + x 1) =
      (fun x => x 0) + (fun x => x 1) from rfl, variance_add h0 h1, hv, hv, hc]
    norm_num [familyCovariance]
  have hL : HasLaw (fun x : FamilySpace n => x 0 + x 1) (gaussianReal 0 1) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hGL.snd.map_eq_gaussianReal, hmL, hvL]
    norm_num
  refine ⟨hGL, hL, hm 1, ?_⟩
  rw [show (fun x : FamilySpace n => x 0 + x 1) =
    (fun x => x 0) + (fun x => x 1) from rfl, covariance_add_right h1 h0 h1, hc, hc]
  norm_num [familyCovariance]

private theorem posterior_formula (n : ℕ) (h t : ℝ) (hh : 0 < h) (hh1 : h < 1)
    (z : Bool) :
    posteriorTable n h t (statusOnlyConfiguration n z) =
      -(h * thresholdDensity t) / (1 - prevalence t) +
        h * thresholdDensity t * (1 / prevalence t + 1 / (1 - prevalence t)) *
          MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caseInd z := by
  obtain ⟨hGL, hL, hm, hc⟩ := family_moments n h hh hh1
  let μ := familyLaw n h
  have : IsProbabilityMeasure μ := hGL.isProbabilityMeasure
  let L : FamilySpace n → ℝ := fun x => x 0 + x 1
  let A : Set (FamilySpace n) := {x | t ≤ L x}
  have hLm : Measurable L := by fun_prop
  have hA : MeasurableSet A := hLm measurableSet_Ici
  have hG := hGL.fst.memLp_two
  have hY := memLp_caseInd (μ := μ) hLm t 2
  have hcov := covariance_caseInd hGL hL hLm t
  rw [covariance_eq_sub hG hY, hm, zero_mul, sub_zero, hc] at hcov
  have hI : (∫ x in A, x 1 ∂μ) = h * thresholdDensity t := by
    rw [← integral_indicator hA]
    calc
      (∫ x, A.indicator (fun x => x 1) x ∂μ) =
          ∫ x, x 1 * caseInd L t x ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          by_cases hx : t ≤ L x <;> simp [A, caseInd, hx]
      _ = h * thresholdDensity t := by simpa only [Pi.mul_apply] using hcov
  have hIc : (∫ x in Aᶜ, x 1 ∂μ) = -(h * thresholdDensity t) := by
    rw [setIntegral_compl hA (hG.integrable (by norm_num)), hm, hI, zero_sub]
  have hK : μ.real A = prevalence t := measureReal_case hL t
  have hKc : μ.real Aᶜ = 1 - prevalence t := by
    rw [measureReal_compl hA, probReal_univ, hK]
  have hcond (B : Set (FamilySpace n)) :
      (∫ x, x 1 ∂cond μ B) = (∫ x in B, x 1 ∂μ) / μ.real B := by
    simp [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real,
      div_eq_mul_inv, mul_comm]
  unfold posteriorTable
  rw [status_event]
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte,
      MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caseInd, mul_zero, add_zero]
    rw [show {x : FamilySpace n | x 0 + x 1 < t} = Aᶜ by
      ext x; simp [A, L, not_le]]
    change (∫ x, x 1 ∂cond μ Aᶜ) = _
    rw [hcond, hIc, hKc]
  · simp only [↓reduceIte, MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caseInd,
      mul_one]
    change (∫ x, x 1 ∂cond μ A) = _
    rw [hcond, hI, hK]
    have hkn : prevalence t ≠ 0 := ne_of_gt (prevalence_pos t)
    have hkcn : 1 - prevalence t ≠ 0 :=
      ne_of_gt (sub_pos.mpr (prevalence_lt_one t))
    field_simp [hkn, hkcn]
    ring

/-- **LT-FH association statistic and reduction to case-control GWAS.**
For the first `N` genotyped individuals, use their posterior mean genetic liabilities as a
continuous phenotype and compare `N r²` with a chi-square reference law with one degree of
freedom. The reference tail is a calibration choice, not an exact finite-sample null law.
The stated asymptotic calibration assumes i.i.d. pairs, independence under the null,
square integrability, and positive population variances. Related individuals and adjusted
analyses require their own calibration.

For a nonempty sample with positive genotype and phenotype variances, the statistic is the
Gaussian regression score test with a fitted intercept and the variance estimated under
the null using divisor `N`. It generalizes the Cochran–Armitage trend test by allowing a
continuous phenotype. Squared correlation is unchanged by any affine phenotype map with
nonzero slope. For `0 < h2 < 1`, with only the offspring's case status observed in the existing
family liability model, the posterior table is `a + b z`, where `z` is the case indicator,
`K = prevalence t`, `a = -h2 φ(t) / (1 - K)` and
`b = h2 φ(t) (1 / K + 1 / (1 - K)) > 0`. Consequently LT-FH equals the existing
Cochran–Armitage statistic. Finite identities use the existing zero-variance convention.
Covariates such as principal components, or BOLT-LMM applied to the posterior phenotype,
are optional extensions of this unadjusted statistic.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price,
“Liability threshold modeling of case-control status and family history of disease increases
association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”,
“Simulations”) and Methods (“LT-FH association statistic”),
https://doi.org/10.1038/s41588-020-0613-6. -/
public theorem ltFhStat_score_test_reduction (g ε : ℕ → ℝ) (N : ℕ) :
    ltFhStat g ε N = N * sampleCorrSq g ε N ∧
    ltFhPValue g ε N = chiSquareMeasure 1 (Set.Ioi (ltFhStat g ε N)) ∧
    (0 < N →
      0 < sampleMean (fun m => g m ^ 2) N - sampleMean g N ^ 2 →
      0 < sampleMean (fun m => ε m ^ 2) N - sampleMean ε N ^ 2 →
      ltFhStat g ε N = regressionScoreStat g ε N) ∧
    (∀ a b : ℝ, b ≠ 0 →
      sampleCorrSq g (fun m => a + b * ε m) N = sampleCorrSq g ε N) ∧
    (∀ (n : ℕ) (h2 t : ℝ), 0 < h2 → h2 < 1 →
      ∀ S : ℕ → Fin 3 × Bool,
      let a := -(h2 * thresholdDensity t) / (1 - prevalence t)
      let b := h2 * thresholdDensity t * (1 / prevalence t + 1 / (1 - prevalence t))
      let ε₀ := fun m => posteriorTable n h2 t (statusOnlyConfiguration n (S m).2)
      let g₀ := fun m => MathlibExt.Biology.StatisticalGenetics.CochranArmitage.score (S m).1
      let z := fun m => MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caseInd (S m).2
      0 < b ∧
      (∀ m, ε₀ m = a + b * z m) ∧
      ltFhStat g₀ ε₀ N = N * sampleCorrSq g₀ z N ∧
      ltFhStat g₀ ε₀ N =
        MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caStat
          (fun m (_ : Unit) => S m) N ()) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ × ℝ),
      iIndepFun X P →
      (∀ m, IdentDistrib (X m) (X 0) P P) →
      IndepFun (fun ω => (X 0 ω).1) (fun ω => (X 0 ω).2) P →
      MemLp (fun ω => (X 0 ω).1) 2 P →
      MemLp (fun ω => (X 0 ω).2) 2 P →
      0 < Var[fun ω => (X 0 ω).1; P] →
      0 < Var[fun ω => (X 0 ω).2; P] →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Z : Ω' → ℝ), HasLaw Z (chiSquareMeasure 1) P' →
      TendstoInDistribution
        (fun M ω => ltFhStat (fun m => (X m ω).1) (fun m => (X m ω).2) M)
        atTop Z (fun _ => P) P')
    := by
  refine ⟨rfl, rfl, regression_identity g ε N, corr_affine g ε N, ?_, ?_⟩
  · intro n h2 t hh2 hh2one S
    dsimp only
    let a := -(h2 * thresholdDensity t) / (1 - prevalence t)
    let b := h2 * thresholdDensity t * (1 / prevalence t + 1 / (1 - prevalence t))
    let ε₀ := fun m => posteriorTable n h2 t (statusOnlyConfiguration n (S m).2)
    let g₀ := fun m => MathlibExt.Biology.StatisticalGenetics.CochranArmitage.score (S m).1
    let z := fun m => MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caseInd (S m).2
    have hb : 0 < b := mul_pos (mul_pos hh2 (thresholdDensity_pos t))
      (add_pos (one_div_pos.mpr (prevalence_pos t))
        (one_div_pos.mpr (sub_pos.mpr (prevalence_lt_one t))))
    have he (m : ℕ) : ε₀ m = a + b * z m := posterior_formula n h2 t hh2 hh2one (S m).2
    have hs : ltFhStat g₀ ε₀ N = N * sampleCorrSq g₀ z N := by
      unfold ltFhStat
      rw [show ε₀ = (fun m => a + b * z m) from funext he,
        corr_affine g₀ z N a b (ne_of_gt hb)]
    refine ⟨hb, he, hs, ?_⟩
    exact hs.trans
      (MathlibExt.Biology.StatisticalGenetics.CochranArmitage.caStat_eq_mul_sampleCorrSq
      (fun m (_ : Unit) => S m) N ()).symm
  · intro Ω _ P _ X hi hid hnull hx hy hvx hvy Ω' _ P' _ Z hZ
    exact tendstoInDistribution_mul_sampleCorrSq hi hid hnull hx hy hvx hvy hZ

end WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted
