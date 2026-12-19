/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Order.Filter.Extr
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Statistics.Slutsky

/-!
# Cross-phenotype meta-analysis statistic

The cross-phenotype meta-analysis (CPMA) statistic of Cotsapas et al. (2011) tests whether the
association p-values of one SNP across `n` phenotypes deviate from uniformity: under the null the
negative logarithms `-log p_k` are exponential of rate one, and CPMA is the likelihood-ratio
statistic `2 [n log (n / S) - n + S]`, `S = -log p_1 - ⋯ - log p_n`, for the rate `λ = 1`.

## Main results

* `cpma_null_limit`: the negative logarithms of independent uniform p-values are independent
  and exponential of rate one; for `n > 0` and `S > 0` the rate `n / S` maximizes the
  exponential log-likelihood, CPMA is twice its improvement over rate one, and `n / S < 1`
  exactly when `S > n`; and under the null CPMA converges in distribution to the chi-square law
  with one degree of freedom as the number of phenotypes tends to infinity.

## Implementation notes

The limit is derived here, by the central limit theorem and Slutsky's theorem rather than by
Wilks' theorem. With `S_n = -log p_1 - ⋯ - log p_n` and `Z_n = (S_n - n) / √n`, CPMA equals
`Z_n ^ 2 * g (S_n / n)` almost surely, where `g x = 2 (x - 1 - log x) / (x - 1) ^ 2` and
`g 1 = 1`. The central limit theorem and `gaussianReal_map_sq` give `Z_n ^ 2 → χ²(1)` in
distribution, the strong law gives `S_n / n → 1` almost surely, a second-order bound on `log`
near `1` makes `g` continuous at `1`, so `g (S_n / n) → 1` in probability, and Slutsky's theorem
concludes.

## References

* C. Cotsapas et al., "Pervasive sharing of genetic effects in autoimmune disease", PLoS Genetics
  7 (2011), e1002254, Materials and Methods, "Cross-phenotype meta-analysis", which defines CPMA
  as the likelihood-ratio test of the rate of `-ln p` and asserts that it is asymptotically
  chi-square with one degree of freedom, https://doi.org/10.1371/journal.pgen.1002254.
-/

@[expose] public section

namespace WantedExt.Biology.CPMAWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators

/-- The sum `S = -log p_1 - ⋯ - log p_n` of the negative logarithms of the association p-values
`p_1, …, p_n ∈ (0, 1]` of one SNP across `n` phenotypes. -/
noncomputable def negLogSum {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ k, -Real.log (p k)

/-- The exponential log-likelihood `ℓ(λ) = n log λ - λ S` of the association p-values
`p_1, …, p_n ∈ (0, 1]` of one SNP across `n` phenotypes, where `S = -log p_1 - ⋯ - log p_n`;
Cotsapas et al. (2011) use it for rates `λ > 0`. For other `λ` the formula reads
`log x = log |x|` for `x ≠ 0` and `log 0 = 0`. -/
noncomputable def logLikelihood {n : ℕ} (p : Fin n → ℝ) (rate : ℝ) : ℝ :=
  (n : ℝ) * Real.log rate - rate * negLogSum p

/-- The estimated exponential rate `λ̂ = n / S` of the association p-values `p_1, …, p_n ∈ (0, 1]`
of one SNP across `n` phenotypes, where `S = -log p_1 - ⋯ - log p_n`. With the convention
`n / 0 = 0` it is `0` when `S = 0`. When `n ≥ 1` and every `p_k = 1`, so that `S = 0`, no rate
maximizes the likelihood: `ℓ(λ) = n log λ` and `ℓ(2λ) = ℓ(λ) + n log 2`. -/
noncomputable def estimatedRate {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (n : ℝ) / negLogSum p

/-- The CPMA statistic `2 [n log (n / S) - n + S]` of the association p-values
`p_1, …, p_n ∈ (0, 1]` of one SNP across `n` phenotypes, where `S = -log p_1 - ⋯ - log p_n`, for
testing the rate `λ = 1`. With `n / 0 = 0` and `log 0 = 0` the formula gives `0` when `n = 0` and
`-2n` when `S = 0 < n`.

Cotsapas et al. (2011) define `CPMA = -2 ln(P[data | λ = 1] / P[data | λ = λ̂])` for the p-values
of one SNP across `n` phenotypes, where `-ln p` is exponential with rate `λ` and `λ̂` is the
maximum-likelihood rate. -/
noncomputable def statistic {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  2 * ((n : ℝ) * Real.log (estimatedRate p) - (n : ℝ) + negLogSum p)

open scoped Topology

/-- Under the uniform law on `(0, 1]`, `-log` has the exponential law of rate one. -/
private theorem hasLaw_neg_log_uniform :
    HasLaw (fun u : ℝ => -Real.log u) (expMeasure 1) (volume[|Ioc (0 : ℝ) 1]) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hvol : volume (Ioc (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioc]
  have : IsProbabilityMeasure (volume[|Ioc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by rw [hvol]; exact one_ne_zero)
      (by rw [hvol]; exact ENNReal.one_ne_top)
  have hm : Measurable (fun u : ℝ => -Real.log u) := Real.measurable_log.neg
  refine ⟨hm.aemeasurable, ?_⟩
  refine Measure.ext_of_Iic _ _ (fun x => ?_)
  rw [Measure.map_apply hm measurableSet_Iic, cond_apply measurableSet_Ioc,
    hvol, inv_one, one_mul, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  have hset : Ioc (0 : ℝ) 1 ∩ (fun u => -Real.log u) ⁻¹' Iic x = Icc (Real.exp (-x)) 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, hx⟩
      refine ⟨?_, hu1⟩
      rw [← Real.exp_log hu0]
      exact Real.exp_le_exp.mpr (by linarith)
    · rintro ⟨hxu, hu1⟩
      have hu0 : 0 < u := (Real.exp_pos _).trans_le hxu
      refine ⟨⟨hu0, hu1⟩, ?_⟩
      have h := Real.log_le_log (Real.exp_pos _) hxu
      rw [Real.log_exp] at h
      linarith
  rw [hset, Real.volume_Icc]
  split_ifs with hx
  · rw [one_mul]
  · rw [ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero, sub_nonpos]
    exact Real.one_le_exp (by linarith)

/-- An exponential variable of rate one is almost surely positive. -/
private theorem ae_pos_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (expMeasure 1) P) : ∀ᵐ ω ∂P, 0 < Y ω := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [hY.ae_iff (p := fun y => 0 < y) (measurableSet_setOfPred.mp measurableSet_Ioi), ae_iff]
  have hset : {y : ℝ | ¬0 < y} = Iic 0 := by
    ext y
    simp
  rw [hset, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  simp

/-- The ratio `g x = 2 (x - 1 - log x) / (x - 1) ^ 2`, with `g 1 = 1`, by which CPMA differs from
the square of the standardized sum. -/
private noncomputable def quadRatio (x : ℝ) : ℝ :=
  if x = 1 then 1 else 2 * (x - 1 - Real.log x) / (x - 1) ^ 2

private theorem measurable_quadRatio : Measurable quadRatio := by
  unfold quadRatio
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  fun_prop

/-- The second-order bound on `log` near `1`: `|g x - 1| ≤ 2 |x - 1| / (1 - |x - 1|)`. -/
private theorem abs_quadRatio_sub_one_le {x : ℝ} (hx : x ≠ 1) (h : |x - 1| < 1) :
    |quadRatio x - 1| ≤ 2 * |x - 1| / (1 - |x - 1|) := by
  have ht : |1 - x| < 1 := by rwa [abs_sub_comm]
  have hb := Real.abs_log_sub_add_sum_range_le ht 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_sub_cancel] at hb
  norm_num at hb
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have habs : |1 - x| = |x - 1| := abs_sub_comm _ _
  have hpos : 0 < |x - 1| := abs_pos.mpr hne
  have hden : 0 < 1 - |x - 1| := by linarith
  have hq : quadRatio x = 2 * (x - 1 - Real.log x) / (x - 1) ^ 2 := by simp [quadRatio, hx]
  have hkey : quadRatio x - 1 = -2 * ((1 - x) + (1 - x) ^ 2 / 2 + Real.log x) / (x - 1) ^ 2 := by
    rw [hq]
    field_simp
    ring
  rw [hkey, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (x - 1) ^ 2),
    show |(-2 : ℝ)| = 2 by norm_num]
  rw [habs] at hb
  have hsq : (x - 1) ^ 2 = |x - 1| ^ 2 := (sq_abs _).symm
  rw [hsq, div_le_div_iff₀ (by positivity) hden]
  calc 2 * |1 - x + (1 - x) ^ 2 / 2 + Real.log x| * (1 - |x - 1|)
      ≤ 2 * (|x - 1| ^ 3 / (1 - |x - 1|)) * (1 - |x - 1|) := by gcongr
    _ = 2 * |x - 1| * |x - 1| ^ 2 := by field_simp

private theorem tendsto_quadRatio : Tendsto quadRatio (𝓝 1) (𝓝 1) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 4), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx1 : |x - 1| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - 1| < ε / 4 := lt_of_lt_of_le hx (min_le_right _ _)
  by_cases h : x = 1
  · simp [quadRatio, h, hε]
  · have hb := abs_quadRatio_sub_one_le h (by linarith)
    have hden : (1 : ℝ) / 2 < 1 - |x - 1| := by linarith
    calc |quadRatio x - 1| ≤ 2 * |x - 1| / (1 - |x - 1|) := hb
      _ ≤ 4 * |x - 1| := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg (x - 1)]
      _ < ε := by linarith

/-- CPMA as the square of the standardized sum times `g` of the mean. -/
private theorem statistic_eq_sq_mul_quadRatio {n : ℕ} (q : Fin n → ℝ)
    (hq : n = 0 ∨ 0 < negLogSum q) :
    statistic q =
      ((√(n : ℝ))⁻¹ * (negLogSum q - n * 1)) ^ 2 * quadRatio ((n : ℝ)⁻¹ * negLogSum q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [statistic, negLogSum]
  · have hS : 0 < negLogSum q := hq.resolve_left hn.ne'
    have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hN.le]
    unfold statistic estimatedRate quadRatio
    split_ifs with hx
    · have hSN : negLogSum q = n := by
        field_simp at hx
        linarith
      rw [hSN, div_self hN.ne', Real.log_one]
      ring
    · have hlog : Real.log ((n : ℝ) / negLogSum q) = -Real.log ((n : ℝ)⁻¹ * negLogSum q) := by
        rw [← Real.log_inv]
        congr 1
        field_simp
      have hSn : negLogSum q - n ≠ 0 := by
        intro h
        apply hx
        rw [show negLogSum q = n by linarith, inv_mul_cancel₀ hN.ne']
      have hn0 : (n : ℝ) ≠ 0 := hN.ne'
      rw [hlog, mul_pow, hsq]
      generalize Real.log ((n : ℝ)⁻¹ * negLogSum q) = L
      have hx' : (n : ℝ)⁻¹ * negLogSum q - 1 = (negLogSum q - n) / n := by
        field_simp
      rw [hx']
      field_simp
      ring

/-- **CPMA null limit and likelihood-ratio construction.** For one SNP, independent
uniform p-values on `(0, 1]` have independent negative logarithms of exponential rate one.
For any nonempty finite sample of p-values in `(0, 1]` with `S > 0`, the positive rate `n / S`
maximizes the exponential log-likelihood, and CPMA is twice its improvement over rate one. Under
this null,
CPMA converges in distribution to the chi-square law with one degree of freedom as the
number of phenotypes tends to infinity.

The finite-sample conditions `n > 0` and `S > 0` make the MLE finite; the all-one sample is
excluded from that calculation. For the sequence of random variables the formulas keep the
conventions `n / 0 = 0` and `log 0 = 0`. The refinement `λ̂ < 1 ↔ S > n` expresses slower decay
and an excess of small p-values on the negative-log scale. The source reads deviations from
uniformity, here an excess of small p-values, as evidence of association with several, though not
necessarily all, phenotypes; it is a statistical interpretation rather than a deterministic
implication about which phenotypes are associated.

Source: C. Cotsapas et al., "Pervasive sharing of genetic effects in autoimmune disease",
PLoS Genetics 7 (2011), e1002254, Results and Materials and Methods,
"Cross-phenotype meta-analysis", https://doi.org/10.1371/journal.pgen.1002254. -/
theorem cpma_null_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ → Ω → ℝ)
    (hind : iIndepFun p P)
    (hnull : ∀ k, pdf.IsUniform (p k) (Ioc (0 : ℝ) 1) P) :
    (iIndepFun (fun k ω => -Real.log (p k ω)) P ∧
      ∀ k, HasLaw (fun ω => -Real.log (p k ω)) (expMeasure 1) P) ∧
    (∀ (n : ℕ) (q : Fin n → ℝ), 0 < n → (∀ k, q k ∈ Ioc (0 : ℝ) 1) →
      0 < negLogSum q →
      0 < estimatedRate q ∧
      IsMaxOn (logLikelihood q) (Ioi 0) (estimatedRate q) ∧
      statistic q = 2 * (logLikelihood q (estimatedRate q) - logLikelihood q 1) ∧
      (estimatedRate q < 1 ↔ (n : ℝ) < negLogSum q)) ∧
    (letI : IsProbabilityMeasure (chiSquareMeasure 1) :=
      isProbabilityMeasure_chiSquareMeasure (by decide)
     TendstoInDistribution
       (fun n ω => statistic (fun k : Fin n => p k.val ω)) atTop
       (fun x : ℝ => x) (fun _ => P) (chiSquareMeasure 1)) := by
  have hY_law : ∀ k, HasLaw (fun ω => -Real.log (p k ω)) (expMeasure 1) P :=
    fun k => hasLaw_neg_log_uniform.fun_comp (hnull k)
  have hY_ind : iIndepFun (fun k ω => -Real.log (p k ω)) P :=
    hind.comp (fun _ x => -Real.log x) (fun _ => Real.measurable_log.neg)
  refine ⟨⟨hY_ind, hY_law⟩, ?_, ?_⟩
  · intro n q hn _ hS
    have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrate : estimatedRate q * negLogSum q = n := by
      unfold estimatedRate
      field_simp
    refine ⟨div_pos hN hS, ?_, ?_, div_lt_one hS⟩
    · rw [isMaxOn_iff]
      intro r hr
      rw [mem_Ioi] at hr
      have ht : 0 < r * negLogSum q / n := by positivity
      have hlog := Real.log_le_sub_one_of_pos ht
      have hsplit : Real.log (r * negLogSum q / n) =
          Real.log r - Real.log (estimatedRate q) := by
        unfold estimatedRate
        rw [Real.log_div (by positivity) hN.ne', Real.log_mul hr.ne' hS.ne',
          Real.log_div hN.ne' hS.ne']
        ring
      rw [hsplit] at hlog
      have key : (n : ℝ) * (Real.log r - Real.log (estimatedRate q)) ≤ r * negLogSum q - n := by
        calc (n : ℝ) * (Real.log r - Real.log (estimatedRate q))
            ≤ (n : ℝ) * (r * negLogSum q / n - 1) := mul_le_mul_of_nonneg_left hlog hN.le
          _ = r * negLogSum q - n := by field_simp
      unfold logLikelihood
      rw [hrate]
      linarith
    · unfold statistic logLikelihood
      rw [hrate, Real.log_one]
      ring
  · have : IsProbabilityMeasure (chiSquareMeasure 1) :=
      isProbabilityMeasure_chiSquareMeasure (by decide)
    set Y : ℕ → Ω → ℝ := fun k ω => -Real.log (p k ω) with hYdef
    have hmean : P[Y 0] = 1 := by
      rw [(hY_law 0).integral_eq_inv_of_expMeasure one_pos, inv_one]
    have hvar : Var[Y 0; P] = 1 := by
      rw [(hY_law 0).variance_eq_of_expMeasure one_pos]
      norm_num
    have hL2 : MemLp (Y 0) 2 P :=
      (hY_law 0).memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (integrable_pow_expMeasure one_pos 2))
    have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i =>
      ⟨(hY_law i).aemeasurable, (hY_law 0).aemeasurable, by
        rw [(hY_law i).map_eq, (hY_law 0).map_eq]⟩
    have hGauss : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Y 0; P].toNNReal) (gaussianReal 0 1) := by
      rw [hvar]
      simp
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hGauss hL2 hY_ind hident
    have hsq := hclt.continuous_comp (continuous_pow 2)
    have hchi := hsq.congr_hasLaw (ρ := chiSquareMeasure 1)
      ⟨by fun_prop, by simpa [Function.comp_def] using gaussianReal_map_sq⟩
      (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquareMeasure 1) (chiSquareMeasure 1))
    have hsum_meas : ∀ n : ℕ, AEMeasurable (fun ω => ∑ k ∈ Finset.range n, Y k ω) P :=
      fun n => Finset.aemeasurable_fun_sum _ (fun k _ => (hY_law k).aemeasurable)
    have hG_meas : ∀ n : ℕ,
        AEMeasurable (fun ω => quadRatio ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω)) P :=
      fun n => measurable_quadRatio.comp_aemeasurable ((hsum_meas n).const_mul _)
    have hslln := strong_law_ae Y ((hY_law 0).integrable_of_expMeasure one_pos)
      (fun i j hij => hY_ind.indepFun hij) hident
    have hG : TendstoInMeasure P
        (fun (n : ℕ) ω => quadRatio ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω)) atTop
        (fun _ => 1) := by
      refine tendstoInMeasure_of_tendsto_ae (fun n => (hG_meas n).aestronglyMeasurable) ?_
      filter_upwards [hslln] with ω hω
      rw [hmean] at hω
      simpa [smul_eq_mul, Function.comp_def] using tendsto_quadRatio.comp hω
    have hprod := hchi.mul_of_tendstoInMeasure_const hG hG_meas
    have hpos : ∀ᵐ ω ∂P, ∀ k, 0 < Y k ω :=
      ae_all_iff.2 fun k => ae_pos_of_hasLaw_expMeasure (hY_law k)
    refine hprod.congr (fun n => ?_) (ae_of_all _ fun ω => one_mul _)
    filter_upwards [hpos] with ω hω
    have hsum : negLogSum (fun k : Fin n => p k.val ω) = ∑ k ∈ Finset.range n, Y k ω := by
      simp only [negLogSum, hYdef]
      exact Fin.sum_univ_eq_sum_range (fun k => -Real.log (p k ω)) n
    have hq : n = 0 ∨ 0 < negLogSum (fun k : Fin n => p k.val ω) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rw [hsum]
        exact Finset.sum_pos (fun k _ => hω k) (Finset.nonempty_range_iff.mpr h.ne')
    rw [statistic_eq_sq_mul_quadRatio _ hq, hsum, hmean]
    rfl

end WantedExt.Biology.CPMAWanted
