/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.Statistics.CochranQ
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# MR-Egger regression dilution and the exposure heterogeneity statistic

`WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.i2GX` defines the
untruncated exposure statistic. The definitions
`WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.exposureSample`,
`WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.outcomeSample`, and
`WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.slopeSample`
use the first `n + 4` variants.

## Main results

`WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.tendsto_eggerSlope_i2GX`
proves the observed variance identity, attenuation bounds, convergence in measure,
negative fixed-design slope–intercept covariance, the ten-percent attenuation identity,
and the three-strength heterogeneity witness under its stated IID, integrability,
InSIDE, orientation, positive-variance, and independent Gaussian-error hypotheses.

The private helpers are:

* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.unit_cov`: empirical moments.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.empirical_limit`: strong law.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.slope_limit`: limiting ratio.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.observed_moments`:
  population variance and covariance.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.design_coeff`:
  fixed-design coefficients.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.linear_cov`:
  covariance of linear combinations.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.fixed_cov`:
  strict negative covariance.
* `WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted.strength_witness`:
  three strengths.

## References

J. Bowden, F. Del Greco M, C. Minelli, G. Davey Smith, N. A. Sheehan and J. R. Thompson,
“Assessing the suitability of summary data for two-sample Mendelian randomization analyses
using MR-Egger regression: the role of the I² statistic”, International Journal of Epidemiology
45(6) (2016), 1961–1974, https://doi.org/10.1093/ije/dyw220, Methods, Equations 1–3, the section
“Assessing regression dilution with I²_GX”, and Figure 2.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
  (eggerSlope eggerIntercept ivwWeight weightedMean weightedCov)
open MathlibExt.Probability.Statistics.MetaAnalysis (cochranQ)

/-- The exposure statistic `I²_GX = (Q_GX - (L - 1)) / Q_GX` of Bowden et al. (2016), where `L`
is the number of variants and `Q_GX` is Cochran's `Q` of the SNP–exposure estimates with
standard errors `seX`. It is not truncated at zero, so it may be negative. It is meaningful
for positive standard errors and nonzero `Q_GX`. -/
noncomputable def i2GX {L : ℕ} (g seX : Fin L → ℝ) : ℝ :=
  (cochranQ (fun j => seX j ^ 2) g - ((L : ℝ) - 1)) / cochranQ (fun j => seX j ^ 2) g

/-- The first `n + 4` SNP–exposure estimates `γ_j + εX_j`. -/
def exposureSample {Ω : Type*} (γ εX : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin (n + 4) → ℝ :=
  fun j => γ j ω + εX j ω

/-- The corresponding SNP–outcome estimates `α_j + β γ_j + εY_j`. -/
def outcomeSample {Ω : Type*} (γ α εY : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    Fin (n + 4) → ℝ :=
  fun j => α j ω + β * γ j ω + εY j ω

/-- The unweighted MR-Egger slope (`eggerSlope` with unit weights): the least-squares slope,
with an intercept, of the first `n + 4` SNP–outcome estimates `outcomeSample` on the SNP–exposure
estimates `exposureSample`. -/
noncomputable def slopeSample {Ω : Type*} (γ α εX εY : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  eggerSlope (fun _ => 1) (exposureSample γ εX n ω) (outcomeSample γ α εY β n ω)


private theorem unit_cov (k : ℕ) (hk : 0 < k) (a b : Fin k → ℝ) :
    weightedCov (fun _ => 1) a b =
      (∑ j, a j * b j) / k - ((∑ j, a j) / k) * ((∑ j, b j) / k) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [weightedCov, weightedMean, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show (∑ j, (a j - (∑ i, a i) / k) * (b j - (∑ i, b i) / k)) =
      ∑ j, (a j * b j - a j * ((∑ i, b i) / k) -
        b j * ((∑ i, a i) / k) + ((∑ i, a i) / k) * ((∑ i, b i) / k)) from
    Finset.sum_congr rfl (fun _ _ => by ring)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem empirical_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → (ℝ × ℝ) × (ℝ × ℝ))
    (hiid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (hind : iIndepFun Z μ)
    (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hint : Integrable (f ∘ Z 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ j : Fin (n + 4), f (Z j ω)) / (n + 4 : ℕ))
      atTop (𝓝 (∫ ω, f (Z 0 ω) ∂μ)) := by
  have h := strong_law_ae_real (fun j => f ∘ Z j) hint
    (fun i j hij => (hind.indepFun hij).comp hf hf)
    (fun j => (hiid j).comp hf)
  filter_upwards [h] with ω hω
  simp only [Fin.sum_univ_eq_sum_range (fun j => f (Z j ω))]
  exact hω.comp (tendsto_add_atTop_nat 4)

private theorem slope_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → (ℝ × ℝ) × (ℝ × ℝ))
    (hmeas : ∀ j, Measurable (Z j))
    (hiid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (hind : iIndepFun Z μ)
    (f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hX : MemLp (f ∘ Z 0) 2 μ) (hY : MemLp (g ∘ Z 0) 2 μ)
    (hvar : Var[f ∘ Z 0; μ] ≠ 0) :
    TendstoInMeasure μ
      (fun n ω => eggerSlope (fun _ => 1)
        (fun j : Fin (n + 4) => f (Z j ω)) (fun j => g (Z j ω)))
      atTop (fun _ => cov[f ∘ Z 0, g ∘ Z 0; μ] / Var[f ∘ Z 0; μ]) := by
  have hXX : Integrable ((fun z => f z * f z) ∘ Z 0) μ := hX.integrable_mul hX
  have hXY : Integrable ((fun z => f z * g z) ∘ Z 0) μ := hX.integrable_mul hY
  have hmx := empirical_limit μ Z hiid hind f hf (hX.integrable one_le_two)
  have hmy := empirical_limit μ Z hiid hind g hg (hY.integrable one_le_two)
  have hmxx := empirical_limit μ Z hiid hind (fun z => f z * f z) (hf.mul hf) hXX
  have hmxy := empirical_limit μ Z hiid hind (fun z => f z * g z) (hf.mul hg) hXY
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold eggerSlope weightedCov weightedMean
    fun_prop
  · filter_upwards [hmx, hmy, hmxx, hmxy] with ω hmx hmy hmxx hmxy
    have hv : (∫ ω, f (Z 0 ω) * f (Z 0 ω) ∂μ) -
        (∫ ω, f (Z 0 ω) ∂μ) * (∫ ω, f (Z 0 ω) ∂μ) = Var[f ∘ Z 0; μ] := by
      rw [← covariance_self hX.aemeasurable, covariance_eq_sub hX hX]
      rfl
    have hc : (∫ ω, f (Z 0 ω) * g (Z 0 ω) ∂μ) -
        (∫ ω, f (Z 0 ω) ∂μ) * (∫ ω, g (Z 0 ω) ∂μ) = cov[f ∘ Z 0, g ∘ Z 0; μ] := by
      rw [covariance_eq_sub hX hY]
      rfl
    have ht := (hmxy.sub (hmx.mul hmy)).div (hmxx.sub (hmx.mul hmx)) (hv ▸ hvar)
    simp only [hc, hv] at ht
    convert ht using 1
    funext n
    simp only [Pi.div_apply, eggerSlope,
      unit_cov (n + 4) (by omega)]

private theorem observed_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ α εX εY : Ω → ℝ) (β : ℝ)
    (hγ : MemLp γ 2 μ) (hα : MemLp α 2 μ)
    (hX : MemLp εX 2 μ) (hY : MemLp εY 2 μ)
    (hinside : IndepFun γ α μ)
    (herrors : IndepFun (fun ω => (γ ω, α ω)) (fun ω => (εX ω, εY ω)) μ)
    (hnonoverlap : IndepFun εX εY μ) :
    Var[fun ω => γ ω + εX ω; μ] = Var[γ; μ] + Var[εX; μ] ∧
    cov[fun ω => γ ω + εX ω, fun ω => α ω + β * γ ω + εY ω; μ] =
      β * Var[γ; μ] := by
  have hgx : IndepFun γ εX μ := herrors.comp measurable_fst measurable_fst
  have hgy : IndepFun γ εY μ := herrors.comp measurable_fst measurable_snd
  have hax : IndepFun α εX μ := herrors.comp measurable_snd measurable_fst
  refine ⟨hgx.variance_fun_add hγ hX, ?_⟩
  have hβ := hγ.const_mul β
  change cov[γ + εX, (α + (fun ω => β * γ ω)) + εY; μ] = _
  rw [covariance_add_left hγ hX ((hα.add hβ).add hY),
    covariance_add_right hγ (hα.add hβ) hY,
    covariance_add_right hγ hα hβ,
    covariance_add_right hX (hα.add hβ) hY,
    covariance_add_right hX hα hβ,
    covariance_const_mul_right, covariance_const_mul_right,
    covariance_self hγ.aemeasurable,
    hinside.covariance_eq_zero hγ hα, hgy.covariance_eq_zero hγ hY,
    hax.symm.covariance_eq_zero hX hα, hgx.symm.covariance_eq_zero hX hγ,
    hnonoverlap.covariance_eq_zero hX hY]
  ring

private theorem design_coeff (k : ℕ) (hk : 0 < k) (x : Fin k → ℝ)
    (hspread : 0 < weightedCov (fun _ => 1) x x) :
    ∃ c : Fin k → ℝ, (∑ j, c j) = 0 ∧ 0 < ∑ j, c j ^ 2 ∧
      ∀ y, eggerSlope (fun _ => 1) x y = ∑ j, c j * y j := by
  have hN : 0 < (k : ℝ) := by exact_mod_cast hk
  let m := weightedMean (fun _ => 1) x
  let S := ∑ j, (x j - m) * (x j - m)
  have hC : weightedCov (fun _ => 1) x x = S / k := by
    simp [weightedCov, S, m]
  have hS : 0 < S := (div_pos_iff_of_pos_right hN).mp (hC ▸ hspread)
  have hm : (∑ j, x j) / k = m := by simp [m, weightedMean]
  have hcenter : (∑ j, (x j - m)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact sub_eq_zero.mpr (by simpa only [mul_comm] using (div_eq_iff hN.ne').mp hm)
  refine ⟨fun j => (x j - m) / S, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, hcenter, zero_div]
  · simp only [div_pow, ← Finset.sum_div]
    have hs : (∑ j, (x j - m) ^ 2) = S := Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hs]
    exact div_pos hS (sq_pos_of_pos hS)
  · intro y
    have hn : weightedCov (fun _ => 1) x y = (∑ j, (x j - m) * y j) / k := by
      simp only [weightedCov, one_mul]
      change (∑ j, (x j - m) * (y j - weightedMean (fun _ => 1) y)) /
        (∑ _ : Fin k, (1 : ℝ)) = _
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcenter, zero_mul,
        sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [eggerSlope, hn, hC]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp

private theorem linear_cov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) (ε : Fin k → Ω → ℝ)
    (hL2 : ∀ j, MemLp (ε j) 2 μ)
    (hcov : ∀ i j, i ≠ j → cov[ε i, ε j; μ] = 0)
    (v : ℝ) (hvar : ∀ j, Var[ε j; μ] = v) (c d : Fin k → ℝ) :
    cov[fun ω => ∑ j, c j * ε j ω, fun ω => ∑ j, d j * ε j ω; μ] =
      v * ∑ j, c j * d j := by
  have hdiag (i j : Fin k) : cov[ε i, ε j; μ] = if i = j then v else 0 := by
    split_ifs with hij
    · subst j
      rw [covariance_self (hL2 i).aemeasurable, hvar]
    · exact hcov i j hij
  rw [covariance_fun_sum_fun_sum (fun j => (hL2 j).const_mul (c j))
    (fun j => (hL2 j).const_mul (d j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hdiag,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem fixed_cov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) (hk : 0 < k)
    (ε : Fin k → Ω → ℝ) (hL2 : ∀ j, MemLp (ε j) 2 μ)
    (hcov : ∀ i j, i ≠ j → cov[ε i, ε j; μ] = 0)
    (v : ℝ) (hv : 0 < v) (hvar : ∀ j, Var[ε j; μ] = v)
    (x : Fin k → ℝ) (hx : ∀ j, 0 < x j)
    (hspread : 0 < weightedCov (fun _ => 1) x x) :
    let b := fun ω => eggerSlope (fun _ => 1) x (fun j => ε j ω)
    let a := fun ω => eggerIntercept (fun _ => 1) x (fun j => ε j ω)
    cov[b, a; μ] = -weightedMean (fun _ => 1) x * Var[b; μ] ∧ cov[b, a; μ] < 0 := by
  dsimp only
  obtain ⟨c, hc, hcsq, hb⟩ := design_coeff k hk x hspread
  let b := fun ω => ∑ j, c j * ε j ω
  let M := fun ω => ∑ j, (1 / k : ℝ) * ε j ω
  have hN : 0 < (k : ℝ) := by exact_mod_cast hk
  have hM (ω : Ω) : weightedMean (fun _ => 1) (fun j => ε j ω) = M ω := by
    simp only [weightedMean, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, M, one_div, ← Finset.mul_sum]
    rw [div_eq_mul_inv, mul_comm]
  have hb2 : MemLp b 2 μ := memLp_finsetSum _ (fun j _ => (hL2 j).const_mul _)
  have hM2 : MemLp M 2 μ := memLp_finsetSum _ (fun j _ => (hL2 j).const_mul _)
  have hbM : cov[b, M; μ] = 0 := by
    rw [linear_cov μ k ε hL2 hcov v hvar c (fun _ => 1 / k)]
    rw [← Finset.sum_mul, hc, zero_mul, mul_zero]
  have hbv : Var[b; μ] = v * ∑ j, c j ^ 2 := by
    rw [← covariance_self hb2.aemeasurable, linear_cov μ k ε hL2 hcov v hvar c c]
    simp only [pow_two]
  have hbpos : 0 < Var[b; μ] := hbv ▸ mul_pos hv hcsq
  have hmpos : 0 < weightedMean (fun _ => 1) x := by
    have hsum : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => hx j)
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    simpa [weightedMean] using div_pos hsum hN
  simp_rw [eggerIntercept, hb, hM]
  change cov[b, M - (fun ω => b ω * weightedMean (fun _ => 1) x); μ] =
    -weightedMean (fun _ => 1) x * Var[b; μ] ∧ _
  have heq : cov[b, M - (fun ω => b ω * weightedMean (fun _ => 1) x); μ] =
      -weightedMean (fun _ => 1) x * Var[b; μ] := by
    rw [covariance_sub_right hb2 hM2 (hb2.mul_const _),
      covariance_mul_const_right, covariance_self hb2.aemeasurable, hbM]
    ring
  exact ⟨heq, heq ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos hmpos) hbpos⟩

private theorem strength_witness (B : ℝ) : ∃ g : Fin 3 → ℝ,
    (∀ j, 0 < g j ∧ B < ivwWeight g (fun _ => 1) j) ∧
    (∀ i j, |g i - g j| ≤ 2) ∧ cochranQ (fun _ => 1) g = 2 := by
  let M := B ^ 2 + 3
  let g : Fin 3 → ℝ := ![M - 1, M, M + 1]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> dsimp [g, M, ivwWeight] <;>
      constructor <;> nlinarith [sq_nonneg B, sq_nonneg (B - 1)]
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [g] <;>
      rw [abs_le] <;> constructor <;> linarith
  · rw [MathlibExt.Probability.Statistics.MetaAnalysis.cochranQ_eq_sum_sq_sub
      (fun _ => by norm_num) M]
    simp [g, Fin.sum_univ_succ]
    ring

/-- **MR-Egger regression dilution.** A precise large-variant, homoskedastic instance of
Bowden et al. (2016): instrument tuples are independent and identically distributed, oriented true
strengths are positive with positive finite variance, pleiotropic effects are square integrable
and satisfy InSIDE, and independent Gaussian exposure and outcome errors, with positive standard
deviations `σX` and `σY`, come from non-overlapping samples. Conditional on the true associations,
the estimates have laws `N(γ_j, σX²)` and `N(α_j + β γ_j, σY²)`. NOME corresponds to `σX = 0`;
here `σX > 0`. Independent identically distributed variants and common standard errors specify
the instance, and each sample has `n + 4` variants.

Writing `D = Var(γ) / (Var(γ) + σX²)`, the observed exposure has variance `Var(γ) + σX²`, so
`0 < D < 1` and `|β D| ≤ |β|`, and the unweighted MR-Egger slope tends in measure to `β D`. For a
fixed positive, nonconstant exposure design, homoskedastic outcome errors give negative
slope–intercept covariance `-mean(exposure) * Var(slope)`. `D = 0.9` gives `|β D − β| = |β|/10`,
that is, 10% relative attenuation when `β ≠ 0`. For every bound `B` there are three positive
strengths, each with inverse-variance
weight above `B` and pairwise within 2, whose Cochran's `Q` with unit standard errors is 2 and
whose `I²_GX` is 0.

Source: J. Bowden, F. Del Greco M, C. Minelli, G. Davey Smith, N. A. Sheehan and J. R. Thompson,
“Assessing the suitability of summary data for two-sample Mendelian randomization analyses
using MR-Egger regression: the role of the I² statistic”, International Journal of Epidemiology
45(6) (2016), 1961–1974, https://doi.org/10.1093/ije/dyw220, Methods, Equations 1–3, the section
“Assessing regression dilution with I²_GX”, and Figure 2. -/
public theorem tendsto_eggerSlope_i2GX {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ α εX εY : ℕ → Ω → ℝ) (β : ℝ)
    (σX σY : ℝ≥0) (hσX : 0 < σX) (hσY : 0 < σY)
    (hmeas : ∀ j, Measurable (fun ω => ((γ j ω, α j ω), (εX j ω, εY j ω))))
    (hiid : ∀ j, IdentDistrib (fun ω => ((γ j ω, α j ω), (εX j ω, εY j ω)))
      (fun ω => ((γ 0 ω, α 0 ω), (εX 0 ω, εY 0 ω))) μ μ)
    (hvariants : iIndepFun (fun j ω => ((γ j ω, α j ω), (εX j ω, εY j ω))) μ)
    (horiented : ∀ᵐ ω ∂μ, 0 < γ 0 ω)
    (hγ : MemLp (γ 0) 2 μ) (hα : MemLp (α 0) 2 μ)
    (hspread : 0 < Var[γ 0; μ])
    (hinside : IndepFun (γ 0) (α 0) μ)
    (herrors : IndepFun (fun ω => (γ 0 ω, α 0 ω)) (fun ω => (εX 0 ω, εY 0 ω)) μ)
    (hnonoverlap : IndepFun (εX 0) (εY 0) μ)
    (hXlaw : HasLaw (εX 0) (gaussianReal 0 (σX ^ 2)) μ)
    (hYlaw : HasLaw (εY 0) (gaussianReal 0 (σY ^ 2)) μ) :
    let D := Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2)
    Var[fun ω => γ 0 ω + εX 0 ω; μ] = Var[γ 0; μ] + (σX : ℝ) ^ 2 ∧
    D = Var[γ 0; μ] / Var[fun ω => γ 0 ω + εX 0 ω; μ] ∧
    0 < D ∧ D < 1 ∧ |β * D| ≤ |β| ∧
    TendstoInMeasure μ (slopeSample γ α εX εY β) atTop (fun _ => β * D) ∧
    (∀ n (x : Fin (n + 4) → ℝ), (∀ j, 0 < x j) →
      0 < weightedCov (fun _ => 1) x x →
      let b := fun ω => eggerSlope (fun _ => 1) x (fun j => εY j ω)
      let a := fun ω => eggerIntercept (fun _ => 1) x (fun j => εY j ω)
      cov[b, a; μ] = -weightedMean (fun _ => 1) x * Var[b; μ] ∧ cov[b, a; μ] < 0) ∧
    (D = 9 / 10 → |β * D - β| = |β| / 10) ∧
    (∀ B : ℝ, ∃ g : Fin 3 → ℝ,
      (∀ j, 0 < g j ∧ B < ivwWeight g (fun _ => 1) j) ∧
      (∀ i j, |g i - g j| ≤ 2) ∧ cochranQ (fun _ => 1) g = 2 ∧ i2GX g (fun _ => 1) = 0)
    := by
  have _ := horiented
  let Z := fun j ω => ((γ j ω, α j ω), (εX j ω, εY j ω))
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => z.1.1 + z.2.1
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => z.1.2 + β * z.1.1 + z.2.2
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hX : MemLp (εX 0) 2 μ := hXlaw.memLp (memLp_id_gaussianReal 2)
  have hY : MemLp (εY 0) 2 μ := hYlaw.memLp (memLp_id_gaussianReal 2)
  have hvX : Var[εX 0; μ] = (σX : ℝ) ^ 2 := by
    rw [hXlaw.variance_eq, variance_id_gaussianReal]
    rfl
  have hvY : Var[εY 0; μ] = (σY : ℝ) ^ 2 := by
    rw [hYlaw.variance_eq, variance_id_gaussianReal]
    rfl
  obtain ⟨hvar, hcov⟩ := observed_moments μ (γ 0) (α 0) (εX 0) (εY 0) β
    hγ hα hX hY hinside herrors hnonoverlap
  rw [hvX] at hvar
  have hσXreal : 0 < (σX : ℝ) := NNReal.coe_pos.mpr hσX
  have hσYreal : 0 < (σY : ℝ) := NNReal.coe_pos.mpr hσY
  have hden : 0 < Var[γ 0; μ] + (σX : ℝ) ^ 2 :=
    add_pos hspread (sq_pos_of_pos hσXreal)
  have hDpos : 0 < Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2) :=
    div_pos hspread hden
  have hDlt : Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2) < 1 := by
    apply (div_lt_one hden).mpr
    linarith [sq_pos_of_pos hσXreal]
  refine ⟨hvar, ?_, hDpos, hDlt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvar]
  · rw [abs_mul, abs_of_pos hDpos]
    exact mul_le_of_le_one_right (abs_nonneg β) hDlt.le
  · have hobsX : MemLp (f ∘ Z 0) 2 μ := hγ.add hX
    have hobsY : MemLp (g ∘ Z 0) 2 μ := (hα.add (hγ.const_mul β)).add hY
    have hvar0 : Var[f ∘ Z 0; μ] ≠ 0 := by
      change Var[fun ω => γ 0 ω + εX 0 ω; μ] ≠ 0
      rw [hvar]
      exact hden.ne'
    have ht := slope_limit μ Z hmeas hiid hvariants f g hf hg hobsX hobsY hvar0
    change TendstoInMeasure μ (slopeSample γ α εX εY β) atTop
      (fun _ => β * (Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2)))
    change TendstoInMeasure μ (slopeSample γ α εX εY β) atTop
      (fun _ => cov[fun ω => γ 0 ω + εX 0 ω,
        fun ω => α 0 ω + β * γ 0 ω + εY 0 ω; μ] /
        Var[fun ω => γ 0 ω + εX 0 ω; μ]) at ht
    simpa only [hcov, hvar, mul_div_assoc] using ht
  · intro n x hx hxspread
    have hyiid (j : ℕ) : IdentDistrib (εY j) (εY 0) μ μ :=
      (hiid j).comp (measurable_snd.comp measurable_snd)
    have hy2 (j : Fin (n + 4)) : MemLp (εY j) 2 μ := (hyiid j).memLp_iff.mpr hY
    have hyvar (j : Fin (n + 4)) : Var[εY j; μ] = (σY : ℝ) ^ 2 :=
      ((hyiid j).variance_eq).trans hvY
    have hycov (i j : Fin (n + 4)) (hij : i ≠ j) : cov[εY i, εY j; μ] = 0 := by
      have h : (i : ℕ) ≠ j := fun heq => hij (Fin.ext heq)
      have hind : IndepFun (εY i) (εY j) μ :=
        (hvariants.indepFun h).comp (measurable_snd.comp measurable_snd)
          (measurable_snd.comp measurable_snd)
      exact hind.covariance_eq_zero (hy2 i) (hy2 j)
    exact fixed_cov μ (n + 4) (by omega) (fun j => εY j) hy2 hycov
      ((σY : ℝ) ^ 2) (sq_pos_of_pos hσYreal) hyvar x hx hxspread
  · intro hD
    rw [hD]
    have heq : β * (9 / 10 : ℝ) - β = -β / 10 := by ring
    rw [heq, abs_div, abs_neg]
    norm_num
  · intro B
    obtain ⟨g, hweights, hdist, hQ⟩ := strength_witness B
    refine ⟨g, hweights, hdist, hQ, ?_⟩
    simp only [i2GX, one_pow, hQ]
    norm_num

end WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted
