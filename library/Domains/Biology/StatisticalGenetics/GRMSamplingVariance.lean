/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.StatisticalGenetics.Relatedness
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Order.Field

/-!
# Sampling variance of single-SNP genetic relationships

The genetic relationship matrix (GRM) of Yang et al. (2010) over `M` SNPs is `A = W * Wᵀ / M`
(`MathlibExt.Biology.StatisticalGenetics.GREML.grm`), where `W` is the standardized genotype
matrix: `W i s = (x i s - 2 * p s) / √(2 * p s * (1 - p s))`, with `x i s ∈ {0, 1, 2}` the allele
count of individual `i` at SNP `s` and `p s ∈ (0, 1)` the allele frequency of SNP `s`. Here each
SNP is Malécot's identity-by-descent model at one locus
(`MathlibExt.Biology.StatisticalGenetics.Relatedness.IBDModel`), and `j`, `k` are two individuals
that are not inbred at any SNP (`F_j = F_k = 0`, so that each of their allele counts takes the
values `0`, `1`, `2` with the Hardy–Weinberg probabilities `(1 - p) ^ 2`, `2 * p * (1 - p)`,
`p ^ 2`) and whose allele counts `x j s` and `x k s` are independent at every SNP. Then, at every
SNP `s`:

* the off-diagonal single-SNP relationship `W j s * W k s` has mean `0` and variance `1`, whatever
  the allele frequency;
* the naive diagonal `W j s ^ 2` has mean `1` and variance
  `(1 - 2 * p s * (1 - p s)) / (2 * p s * (1 - p s))`, an expression that tends to `+∞` as the
  allele frequency tends to `0` or to `1`;
* the GCTA diagonal estimator
  `1 + (x j s ^ 2 - (1 + 2 * p s) * x j s + 2 * p s ^ 2) / (2 * p s * (1 - p s))`
  (`MathlibExt.Biology.StatisticalGenetics.Relatedness.IBDModel.grmDiag`) has mean `1` and
  variance `1`, whatever the allele frequency.

If moreover the pairs `(x j s, x k s)` of different SNPs are pairwise independent, the GRM entry
`A j k = (∑ s, W j s * W k s) / M` and the average over the SNPs of the GCTA diagonal estimators of
`j` both have variance `1 / M`; for `M = 0` both sides are `0`, by the convention `x / 0 = 0`.

`relationship_sampling_variance` states all of this. Yang et al. (2010, Online Methods) give the
two single-SNP variances, the mean `1 + F` of the GCTA estimator and its variance `1` when
`F = 0` (their equation [5]), and the averages over SNPs (their equation [6]), whose sampling
variance they relate to the single-SNP variance `1`. The allele frequencies are known parameters
here: estimates that plug in sample allele frequencies are not covered.

## Main results

* `relationship_sampling_variance`: the means and the sampling variances of the single-SNP
  relationships, the unbounded variance of the naive diagonal at rare alleles, and the variance
  `1 / M` of the averages over `M` independent SNPs.

## References

* J. Yang, B. Benyamin, B. P. McEvoy, et al., *Common SNPs explain a large proportion of the
  heritability for human height*, Nat. Genet. 42 (2010), 565–569.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.StatisticalGenetics.Relatedness
open MathlibExt.Biology.StatisticalGenetics.GREML (grm)

namespace Domains.Biology.StatisticalGenetics.GRMSamplingVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}

/-! ### Functions of one allele count -/

/-- An allele count takes the values `0`, `1` and `2`. -/
private theorem genotype_mem (D : IBDModel μ ι) (i : ι) (ω : Ω) :
    D.genotype i ω = 0 ∨ D.genotype i ω = 1 ∨ D.genotype i ω = 2 := by
  rcases D.allele_mem (i, 0) ω with h0 | h0 <;> rcases D.allele_mem (i, 1) ω with h1 | h1 <;>
    simp only [IBDModel.genotype, h0, h1] <;> norm_num

/-- A centred allele count is at most `2` in absolute value. -/
private theorem abs_genotype_sub_le (D : IBDModel μ ι) (i : ι) (ω : Ω) :
    |D.genotype i ω - 2 * D.p| ≤ 2 := by
  have := D.p_pos
  have := D.p_lt_one
  rcases genotype_mem D i ω with h | h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;> linarith

/-- Any function of an allele count is affine in the count and in the product of the two allele
indicators. -/
private theorem comp_genotype (D : IBDModel μ ι) (f : ℝ → ℝ) (i : ι) (ω : Ω) :
    f (D.genotype i ω) = f 0 + (f 1 - f 0) * D.genotype i ω +
      (f 2 - 2 * f 1 + f 0) * (D.allele (i, 0) ω * D.allele (i, 1) ω) := by
  rcases D.allele_mem (i, 0) ω with h0 | h0 <;> rcases D.allele_mem (i, 1) ω with h1 | h1 <;>
    simp only [IBDModel.genotype, h0, h1, add_zero, zero_add, one_add_one_eq_two] <;> ring

private theorem measurable_genotype (D : IBDModel μ ι) (i : ι) : Measurable (D.genotype i) :=
  (D.measurable_allele _).add (D.measurable_allele _)

private theorem measurable_grm (D : IBDModel μ ι) (i j : ι) : Measurable (D.grm i j) :=
  (((measurable_genotype D i).sub_const _).mul ((measurable_genotype D j).sub_const _)).div_const _

variable [IsProbabilityMeasure μ]

/-- The mean of a function of an allele count. -/
private theorem integral_comp_genotype (D : IBDModel μ ι) (f : ℝ → ℝ) (i : ι) :
    ∫ ω, f (D.genotype i ω) ∂μ = f 0 + (f 1 - f 0) * (2 * D.p) +
      (f 2 - 2 * f 1 + f 0) * (D.p ^ 2 + D.p * (1 - D.p) * D.inbreeding i) := by
  simp_rw [comp_genotype D f i]
  rw [integral_add (by exact (integrable_const _).add ((D.integrable_genotype i).const_mul _))
      (by exact (D.integrable_allele_mul _ _).const_mul _),
    integral_add (by exact integrable_const _) (by exact (D.integrable_genotype i).const_mul _),
    integral_const, integral_const_mul, integral_const_mul, D.integral_genotype,
    D.integral_allele_mul]
  simp only [probReal_univ, smul_eq_mul, one_mul, IBDModel.inbreeding]

/-- The mean of a function of the allele count of a non-inbred individual: the count takes the
values `0`, `1`, `2` with probabilities `(1 - p) ^ 2`, `2 * p * (1 - p)`, `p ^ 2`. -/
private theorem integral_comp_genotype_of_inbreeding_eq_zero (D : IBDModel μ ι) (f : ℝ → ℝ)
    {i : ι} (hi : D.inbreeding i = 0) :
    ∫ ω, f (D.genotype i ω) ∂μ =
      (1 - D.p) ^ 2 * f 0 + 2 * D.p * (1 - D.p) * f 1 + D.p ^ 2 * f 2 := by
  rw [integral_comp_genotype, hi]
  ring

/-- A function of an allele count is square integrable. -/
private theorem memLp_comp_genotype (D : IBDModel μ ι) (f : ℝ → ℝ) (i : ι) :
    MemLp (fun ω => f (D.genotype i ω)) 2 μ := by
  have hmeas : Measurable fun ω => f (D.genotype i ω) := by
    simp_rw [comp_genotype D f i]
    exact (measurable_const.add (measurable_const.mul (measurable_genotype D i))).add
      (measurable_const.mul ((D.measurable_allele _).mul (D.measurable_allele _)))
  refine MemLp.of_bound hmeas.aestronglyMeasurable (|f 0| + |f 1| + |f 2|)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  have := abs_nonneg (f 0)
  have := abs_nonneg (f 1)
  have := abs_nonneg (f 2)
  rcases genotype_mem D i ω with h | h | h <;> rw [h] <;> linarith

/-- The single-SNP relationship is square integrable. -/
private theorem memLp_grm (D : IBDModel μ ι) (i j : ι) : MemLp (D.grm i j) 2 μ := by
  have hc : 0 < 2 * D.p * (1 - D.p) := by
    have := D.p_pos
    have := D.p_lt_one
    nlinarith
  refine MemLp.of_bound (measurable_grm D i j).aestronglyMeasurable (2 * 2 / (2 * D.p * (1 - D.p)))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, IBDModel.grm, abs_div, abs_of_pos hc, abs_mul]
  gcongr
  · exact abs_genotype_sub_le D i ω
  · exact abs_genotype_sub_le D j ω

/-! ### One SNP -/

/-- The off-diagonal single-SNP relationship of two individuals with independent allele counts has
mean `0`. -/
private theorem integral_grm_of_indepFun (D : IBDModel μ ι) {j k : ι}
    (hjk : D.genotype j ⟂ᵢ[μ] D.genotype k) : ∫ ω, D.grm j k ω ∂μ = 0 := by
  have hind : (fun ω => D.genotype j ω - 2 * D.p) ⟂ᵢ[μ]
      (fun ω => (D.genotype k ω - 2 * D.p) / (2 * D.p * (1 - D.p))) :=
    hjk.comp (φ := fun x => x - 2 * D.p) (ψ := fun x => (x - 2 * D.p) / (2 * D.p * (1 - D.p)))
      (by fun_prop) (by fun_prop)
  have h := hind.integral_fun_mul_eq_mul_integral
    ((measurable_genotype D j).sub_const _).aestronglyMeasurable
    (((measurable_genotype D k).sub_const _).div_const _).aestronglyMeasurable
  calc ∫ ω, D.grm j k ω ∂μ
      = ∫ ω, (D.genotype j ω - 2 * D.p) *
          ((D.genotype k ω - 2 * D.p) / (2 * D.p * (1 - D.p))) ∂μ := by
        simp only [IBDModel.grm, mul_div_assoc]
    _ = (∫ ω, (fun x => x - 2 * D.p) (D.genotype j ω) ∂μ) *
          ∫ ω, (D.genotype k ω - 2 * D.p) / (2 * D.p * (1 - D.p)) ∂μ := h
    _ = 0 := by
        rw [integral_comp_genotype D (fun x => x - 2 * D.p) j]
        ring

/-- The square of the off-diagonal single-SNP relationship of two non-inbred individuals with
independent allele counts has mean `1`. -/
private theorem integral_grm_sq_of_indepFun (D : IBDModel μ ι) {j k : ι}
    (hj : D.inbreeding j = 0) (hk : D.inbreeding k = 0)
    (hjk : D.genotype j ⟂ᵢ[μ] D.genotype k) : ∫ ω, D.grm j k ω ^ 2 ∂μ = 1 := by
  have hind : D.grm j j ⟂ᵢ[μ] D.grm k k :=
    hjk.comp (φ := fun x => (x - 2 * D.p) * (x - 2 * D.p) / (2 * D.p * (1 - D.p)))
      (ψ := fun x => (x - 2 * D.p) * (x - 2 * D.p) / (2 * D.p * (1 - D.p)))
      (by fun_prop) (by fun_prop)
  have hsq : ∀ ω, D.grm j k ω ^ 2 = D.grm j j ω * D.grm k k ω := fun ω => by
    simp only [IBDModel.grm]
    ring
  simp_rw [hsq]
  rw [hind.integral_fun_mul_eq_mul_integral (measurable_grm D j j).aestronglyMeasurable
      (measurable_grm D k k).aestronglyMeasurable, D.integral_grm_self, D.integral_grm_self, hj,
    hk]
  norm_num

/-- The off-diagonal single-SNP relationship of two non-inbred individuals with independent allele
counts has variance `1`. -/
private theorem variance_grm_of_indepFun (D : IBDModel μ ι) {j k : ι}
    (hj : D.inbreeding j = 0) (hk : D.inbreeding k = 0)
    (hjk : D.genotype j ⟂ᵢ[μ] D.genotype k) : Var[D.grm j k; μ] = 1 := by
  rw [variance_eq_sub (memLp_grm D j k)]
  simp only [Pi.pow_apply]
  rw [integral_grm_sq_of_indepFun D hj hk hjk, integral_grm_of_indepFun D hjk]
  norm_num

/-- The naive diagonal single-SNP relationship of a non-inbred individual has variance
`(1 - 2 * p * (1 - p)) / (2 * p * (1 - p))`. -/
private theorem variance_grm_self (D : IBDModel μ ι) {j : ι} (hj : D.inbreeding j = 0) :
    Var[D.grm j j; μ] = (1 - 2 * D.p * (1 - D.p)) / (2 * D.p * (1 - D.p)) := by
  have hp := D.p_pos
  have hq := sub_pos.2 D.p_lt_one
  have hsq : ∫ ω, D.grm j j ω ^ 2 ∂μ = 1 / (2 * D.p * (1 - D.p)) := by
    calc ∫ ω, D.grm j j ω ^ 2 ∂μ
        = ∫ ω, (fun x => ((x - 2 * D.p) * (x - 2 * D.p) / (2 * D.p * (1 - D.p))) ^ 2)
            (D.genotype j ω) ∂μ := rfl
      _ = 1 / (2 * D.p * (1 - D.p)) := by
          rw [integral_comp_genotype_of_inbreeding_eq_zero D
            (fun x => ((x - 2 * D.p) * (x - 2 * D.p) / (2 * D.p * (1 - D.p))) ^ 2) hj]
          field_simp
          ring
  rw [variance_eq_sub (memLp_grm D j j)]
  simp only [Pi.pow_apply]
  rw [hsq, D.integral_grm_self, hj]
  field_simp
  ring

/-- The GCTA diagonal estimator of a non-inbred individual has variance `1`. -/
private theorem variance_grmDiag (D : IBDModel μ ι) {j : ι} (hj : D.inbreeding j = 0) :
    Var[D.grmDiag j; μ] = 1 := by
  have hp := D.p_pos
  have hq := sub_pos.2 D.p_lt_one
  set f : ℝ → ℝ := fun x => 1 + (x ^ 2 - (1 + 2 * D.p) * x + 2 * D.p ^ 2) / (2 * D.p * (1 - D.p))
    with hf
  have hsq : ∫ ω, D.grmDiag j ω ^ 2 ∂μ = 2 := by
    calc ∫ ω, D.grmDiag j ω ^ 2 ∂μ = ∫ ω, (fun x => f x ^ 2) (D.genotype j ω) ∂μ := rfl
      _ = 2 := by
          rw [integral_comp_genotype_of_inbreeding_eq_zero D (fun x => f x ^ 2) hj, hf]
          field_simp
          ring
  have hmem : MemLp (D.grmDiag j) 2 μ := memLp_comp_genotype D f j
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [hsq, D.integral_grmDiag, hj]
  norm_num

/-! ### The naive diagonal at rare alleles -/

private theorem tendsto_variance_formula {l : Filter ℝ}
    (h0 : Tendsto (fun p : ℝ => 2 * p * (1 - p)) l (𝓝 0)) (h1 : Set.Ioo 0 1 ∈ l) :
    Tendsto (fun p : ℝ => (1 - 2 * p * (1 - p)) / (2 * p * (1 - p))) l atTop := by
  have hpos : ∀ᶠ p in l, 0 < 2 * p * (1 - p) := by
    filter_upwards [h1] with p hp
    exact mul_pos (mul_pos two_pos hp.1) (sub_pos.2 hp.2)
  have hg : Tendsto (fun p : ℝ => 2 * p * (1 - p)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
  refine (hg.inv_tendsto_nhdsGT_zero.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
  filter_upwards [hpos] with p hp
  simp only [Pi.inv_apply]
  rw [sub_div, div_self hp.ne', one_div]
  ring

/-! ### The statement -/

/-- **Sampling variance of single-SNP genetic relationships** (Yang et al. 2010, Online Methods).
Let `D s` (`s : Fin M`) be identity-by-descent models (`IBDModel`) of `M` SNPs for the same
individuals `Fin N` on one probability space, SNP `s` having allele frequency `p s ∈ (0, 1)`,
allele counts `x i s ∈ {0, 1, 2}` and inbreeding coefficients `F i s`, and let `W` be the
standardized genotype matrix, `W i s = (x i s - 2 * p s) / √(2 * p s * (1 - p s))`. Let `j`, `k`
be individuals that are not inbred at any SNP (`F j s = F k s = 0`, so that `x j s` and `x k s`
are `Binomial(2, p s)`) and whose allele counts `x j s` and `x k s` are independent at every SNP
`s`. Then:

1. at every SNP `s`, the off-diagonal single-SNP relationship `W j s * W k s` has mean `0` and
   variance `1`;
2. at every SNP `s`, the naive diagonal single-SNP relationship `W j s ^ 2` has mean `1` and
   variance `(1 - 2 * p s * (1 - p s)) / (2 * p s * (1 - p s))`; and
   `(1 - 2 * p * (1 - p)) / (2 * p * (1 - p))` tends to `+∞` as `p` tends to `0` from above and
   as `p` tends to `1` from below;
3. at every SNP `s`, the GCTA diagonal estimator of `j` (`grmDiag`),
   `Ã j s = 1 + (x j s ^ 2 - (1 + 2 * p s) * x j s + 2 * p s ^ 2) / (2 * p s * (1 - p s))`,
   has mean `1` and variance `1`;
4. if the pairs `(x j s, x k s)` of different SNPs are pairwise independent, the GRM entry
   `grm W j k = (∑ s, W j s * W k s) / M` and the average `(∑ s, Ã j s) / M` both have variance
   `1 / M` (for `M = 0` both sides are `0`, by the convention `x / 0 = 0`).

Yang et al. give the variances in 1 and 2, the estimator in 3 with its mean and its variance
(their equation [5]), and the averages in 4 (their equation [6]). -/
theorem relationship_sampling_variance {N M : ℕ} (D : Fin M → IBDModel μ (Fin N))
    (W : Ω → Matrix (Fin N) (Fin M) ℝ)
    (hW : ∀ ω i s, W ω i s =
      ((D s).genotype i ω - 2 * (D s).p) / √(2 * (D s).p * (1 - (D s).p)))
    {j k : Fin N} (hj : ∀ s, (D s).inbreeding j = 0) (hk : ∀ s, (D s).inbreeding k = 0)
    (hjk : ∀ s, (D s).genotype j ⟂ᵢ[μ] (D s).genotype k) :
    (∀ s, (∫ ω, W ω j s * W ω k s ∂μ = 0 ∧ Var[fun ω => W ω j s * W ω k s; μ] = 1) ∧
      (∫ ω, W ω j s ^ 2 ∂μ = 1 ∧
        Var[fun ω => W ω j s ^ 2; μ] =
          (1 - 2 * (D s).p * (1 - (D s).p)) / (2 * (D s).p * (1 - (D s).p))) ∧
      (∫ ω, (D s).grmDiag j ω ∂μ = 1 ∧ Var[(D s).grmDiag j; μ] = 1)) ∧
    (Tendsto (fun p : ℝ => (1 - 2 * p * (1 - p)) / (2 * p * (1 - p))) (𝓝[>] 0) atTop ∧
      Tendsto (fun p : ℝ => (1 - 2 * p * (1 - p)) / (2 * p * (1 - p))) (𝓝[<] 1) atTop) ∧
    ((Pairwise fun s t => (fun ω => ((D s).genotype j ω, (D s).genotype k ω)) ⟂ᵢ[μ]
        fun ω => ((D t).genotype j ω, (D t).genotype k ω)) →
      Var[fun ω => grm (W ω) j k; μ] = 1 / M ∧
        Var[fun ω => (∑ s, (D s).grmDiag j ω) / M; μ] = 1 / M) := by
  have hWW : ∀ s ω i i', W ω i s * W ω i' s = (D s).grm i i' ω := fun s ω i i' => by
    have hc : 0 ≤ 2 * (D s).p * (1 - (D s).p) := by
      have := (D s).p_pos
      have := (D s).p_lt_one
      nlinarith
    rw [hW, hW, div_mul_div_comm, Real.mul_self_sqrt hc]
    rfl
  have hWsq : ∀ s ω i, W ω i s ^ 2 = (D s).grm i i ω := fun s ω i => by
    rw [sq, hWW]
  have hfinal : ((M : ℝ)⁻¹) ^ 2 * ∑ _s : Fin M, (1 : ℝ) = 1 / M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rcases eq_or_ne (M : ℝ) 0 with h | h
    · simp [h]
    · field_simp
  refine ⟨fun s => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, fun hind => ⟨?_, ?_⟩⟩
  · simp_rw [hWW s]
    exact integral_grm_of_indepFun (D s) (hjk s)
  · simp_rw [hWW s]
    exact variance_grm_of_indepFun (D s) (hj s) (hk s) (hjk s)
  · simp_rw [hWsq s]
    rw [(D s).integral_grm_self, hj s, add_zero]
  · simp_rw [hWsq s]
    exact variance_grm_self (D s) (hj s)
  · rw [(D s).integral_grmDiag, hj s, add_zero]
  · exact variance_grmDiag (D s) (hj s)
  · refine tendsto_variance_formula ?_ (Ioo_mem_nhdsGT zero_lt_one)
    exact ((by fun_prop : Continuous fun p : ℝ => 2 * p * (1 - p)).tendsto' 0 0
      (by norm_num)).mono_left nhdsWithin_le_nhds
  · refine tendsto_variance_formula ?_ (Ioo_mem_nhdsLT zero_lt_one)
    exact ((by fun_prop : Continuous fun p : ℝ => 2 * p * (1 - p)).tendsto' 1 0
      (by norm_num)).mono_left nhdsWithin_le_nhds
  · have hfun : (fun ω => grm (W ω) j k) = fun ω => (M : ℝ)⁻¹ * (∑ s, (D s).grm j k) ω := by
      funext ω
      simp only [grm, hWW, Finset.sum_apply]
      rw [div_eq_inv_mul]
    have hpair : Set.Pairwise (Finset.univ : Finset (Fin M)) fun s t =>
        (D s).grm j k ⟂ᵢ[μ] (D t).grm j k := fun s _ t _ hst =>
      (hind hst).comp
        (φ := fun z : ℝ × ℝ => (z.1 - 2 * (D s).p) * (z.2 - 2 * (D s).p) /
          (2 * (D s).p * (1 - (D s).p)))
        (ψ := fun z : ℝ × ℝ => (z.1 - 2 * (D t).p) * (z.2 - 2 * (D t).p) /
          (2 * (D t).p * (1 - (D t).p)))
        (by fun_prop) (by fun_prop)
    rw [hfun, variance_const_mul,
      IndepFun.variance_sum (fun s _ => memLp_grm (D s) j k) hpair]
    simp_rw [fun s => variance_grm_of_indepFun (D s) (hj s) (hk s) (hjk s)]
    exact hfinal
  · have hfun : (fun ω => (∑ s, (D s).grmDiag j ω) / M) =
        fun ω => (M : ℝ)⁻¹ * (∑ s, (D s).grmDiag j) ω := by
      funext ω
      rw [Finset.sum_apply, div_eq_inv_mul]
    have hpair : Set.Pairwise (Finset.univ : Finset (Fin M)) fun s t =>
        (D s).grmDiag j ⟂ᵢ[μ] (D t).grmDiag j := fun s _ t _ hst =>
      (hind hst).comp
        (φ := fun z : ℝ × ℝ => 1 + (z.1 ^ 2 - (1 + 2 * (D s).p) * z.1 + 2 * (D s).p ^ 2) /
          (2 * (D s).p * (1 - (D s).p)))
        (ψ := fun z : ℝ × ℝ => 1 + (z.1 ^ 2 - (1 + 2 * (D t).p) * z.1 + 2 * (D t).p ^ 2) /
          (2 * (D t).p * (1 - (D t).p)))
        (by fun_prop) (by fun_prop)
    have hmem : ∀ s ∈ (Finset.univ : Finset (Fin M)), MemLp ((D s).grmDiag j) 2 μ := fun s _ =>
      memLp_comp_genotype (D s)
        (fun x => 1 + (x ^ 2 - (1 + 2 * (D s).p) * x + 2 * (D s).p ^ 2) /
          (2 * (D s).p * (1 - (D s).p))) j
    rw [hfun, variance_const_mul, IndepFun.variance_sum hmem hpair]
    simp_rw [fun s => variance_grmDiag (D s) (hj s)]
    exact hfinal

end Domains.Biology.StatisticalGenetics.GRMSamplingVariance
