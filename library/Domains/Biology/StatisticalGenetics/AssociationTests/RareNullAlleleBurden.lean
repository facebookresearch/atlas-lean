/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Liability variance explained by a rare null-allele burden

In the liability threshold model $\ell = \beta G + \varepsilon$, where $G$ counts the null alleles
of a genotype in Hardy–Weinberg proportions with null-allele frequency $q$ and $\varepsilon$ is an
independent normal residual of variance $\sigma^2$, the burden explains the fraction
$2q(1-q)\beta^2 / (2q(1-q)\beta^2 + \sigma^2)$ of the liability variance. For a standard normal
residual a heterozygous carrier is a case with probability $1 - \Phi(T - \beta)$, a non-carrier with
probability $1 - \Phi(T)$, and the prevalence lies within $1 - (1 - q)^2 \le 2q$ of $1 - \Phi(T)$
(`varianceExplained_rareNullBurden`).
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability

namespace Domains.Biology.StatisticalGenetics.RareNullAlleleBurden

/-- **Liability variance explained by a rare null-allele burden.** Let the rare alleles of a gene
have total population frequency $f \in (0, 1)$, a fraction $\alpha \in (0, 1]$ of them null, so
that the null alleles have frequency $q = \alpha f$. Let the genotype be that of an offspring of
random mating in a parental generation whose null-allele frequency is $q$, so that its two alleles
are independent and each is null with probability $q$ (Hardy–Weinberg proportions), and let
$G \in \{0, 1, 2\}$ be its number of null alleles. Let the liability be
$\ell = \beta G + \varepsilon$ for a real $\beta$, where the residual $\varepsilon$ is normal with
mean $0$ and variance $\sigma^2 \ge 0$ and is independent of the genotype. Then

$$\operatorname{Var}(\beta G) = 2q(1-q)\beta^2, \qquad
\operatorname{Var}(\ell) = 2q(1-q)\beta^2 + \sigma^2,$$

so the burden explains the fraction
$V = \operatorname{Var}(\beta G) / \operatorname{Var}(\ell) = 2q(1-q)\beta^2 / (2q(1-q)\beta^2 +
\sigma^2)$ of the liability variance, and $V = 2q(1-q)\beta^2$ when $\operatorname{Var}(\ell) = 1$.
When $\beta = 0$ and $\sigma^2 = 0$ the liability is constant and both sides of the formula for $V$
read $0 / 0$, taken as $0$. If $\sigma^2 = 1$, then for every threshold $T$ an individual is a case,
$\ell \ge T$, with probability $1 - \Phi(T - \beta)$ given $G = 1$ and with probability
$1 - \Phi(T)$ given $G = 0$, where $\Phi$ is the standard normal distribution function, and the
probability of being a case differs from $\kappa = 1 - \Phi(T)$ by at most the frequency
$1 - (1 - q)^2 \le 2q$ of individuals carrying a null allele, so that $P(\text{case}) = \kappa$ to
first order in $q$.

The case event is $\{\ell \ge T\}$, the case indicator of the threshold model; for $\sigma^2 = 1$ it
differs from the page's $\{\ell > T\}$ by a null set. In the conditional case probabilities,
carriers are taken to be heterozygotes, as in the page's expansion. The share $V / h^2$ of the
heritability, the fit of $q$ and $\beta$ from carrier counts and the T1 burden test are not
formalized.

Source: Derived here from the
[Liability variance explained by a rare null-allele burden](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/liability-variance-explained-by-a-rare-null-allele-burden.md),
which credits [R. Do, N. O. Stitziel, H.-H. Won, A. B. Jørgensen, S. Duga, P. Angelica Merlini et
al., *Exome sequencing identifies rare LDLR and APOA5 alleles conferring risk for myocardial
infarction* (Methods, *Rare Variant Association Analysis*, *Estimation of Heritability Explained
by a Burden of Rare Mutations in the APOA5 and LDLR Genes* and *Sample Size Extrapolations and
Power Calculations for Burden of Rare Variants*)][do2015exome] (not read; unverified) -/
theorem varianceExplained_rareNullBurden
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (f : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1)
    (G₀ : PMF (Bool × Bool)) (hq : (gamete G₀ true).toReal = α * f)
    {geno : Ω → Bool × Bool} (hgeno_meas : Measurable geno)
    (hgeno : HasLaw geno (offspring G₀).toMeasure P)
    (β : ℝ) (v : NNReal) {ε : Ω → ℝ} (hε_meas : Measurable ε) (hε : HasLaw ε (gaussianReal 0 v) P)
    (hind : IndepFun geno ε P) :
    let q : ℝ := α * f
    let G : Ω → ℕ := fun ω ↦ (geno ω).1.toNat + (geno ω).2.toNat
    let ℓ : Ω → ℝ := fun ω ↦ β * G ω + ε ω
    Var[fun ω ↦ β * G ω; P] = 2 * q * (1 - q) * β ^ 2 ∧
      Var[ℓ; P] = 2 * q * (1 - q) * β ^ 2 + v ∧
      Var[fun ω ↦ β * G ω; P] / Var[ℓ; P] =
        2 * q * (1 - q) * β ^ 2 / (2 * q * (1 - q) * β ^ 2 + v) ∧
      (Var[ℓ; P] = 1 → Var[fun ω ↦ β * G ω; P] / Var[ℓ; P] = 2 * q * (1 - q) * β ^ 2) ∧
      (v = 1 → ∀ T : ℝ,
        ∫ ω, caseInd ℓ T ω ∂P[|G ⁻¹' {1}] = 1 - cdf (gaussianReal 0 1) (T - β) ∧
          ∫ ω, caseInd ℓ T ω ∂P[|G ⁻¹' {0}] = 1 - cdf (gaussianReal 0 1) T ∧
          |∫ ω, caseInd ℓ T ω ∂P - (1 - cdf (gaussianReal 0 1) T)| ≤ 1 - (1 - q) ^ 2 ∧
          |∫ ω, caseInd ℓ T ω ∂P - (1 - cdf (gaussianReal 0 1) T)| ≤ 2 * q) := by
  intro q G ℓ
  classical
  set ν : Measure (Bool × Bool) := (offspring G₀).toMeasure with hν
  have hpt : (gamete G₀ true).toReal = q := hq
  have hpf : (gamete G₀ false).toReal = 1 - q := by linarith [freq_true_add_freq_false G₀]
  have hq0 : 0 < q := mul_pos α.2.1 f.2.1
  have hq1 : q < 1 := by
    have : q ≤ f := by
      simpa [q] using mul_le_of_le_one_left f.2.1.le α.2.2
    exact this.trans_lt f.2.2
  -- The Hardy–Weinberg masses of the four ordered genotypes.
  have hmass : ∀ x : Bool × Bool,
      ν.real {x} = (gamete G₀ x.1).toReal * (gamete G₀ x.2).toReal := by
    rintro ⟨a, b⟩
    rw [measureReal_def, hν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      offspring_apply, ENNReal.toReal_mul]
  -- The null-allele count as a function of the genotype.
  let cnt : Bool × Bool → ℝ := fun x ↦ ((x.1.toNat + x.2.toNat : ℕ) : ℝ)
  have hcnt_meas : Measurable cnt := measurable_of_finite cnt
  have hmean : ν[cnt] = 2 * q := by
    rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hmass, cnt, smul_eq_mul, hpt, hpf,
      Bool.toNat_true, Bool.toNat_false]
    push_cast
    ring
  have hvarcnt : Var[cnt; ν] = 2 * q * (1 - q) := by
    rw [variance_eq_integral hcnt_meas.aemeasurable, hmean,
      integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hmass, cnt, smul_eq_mul, hpt, hpf,
      Bool.toNat_true, Bool.toNat_false]
    push_cast
    ring
  have hGcnt : (fun ω ↦ (G ω : ℝ)) = cnt ∘ geno := rfl
  have hvarG : Var[fun ω ↦ (G ω : ℝ); P] = 2 * q * (1 - q) := by
    rw [hGcnt, ← variance_map hcnt_meas.aemeasurable hgeno.aemeasurable, hgeno.map_eq, hvarcnt]
  have hvarβG : Var[fun ω ↦ β * G ω; P] = 2 * q * (1 - q) * β ^ 2 := by
    rw [variance_const_mul, hvarG]
    ring
  -- The residual and its independence from the burden term.
  have hvarε : Var[ε; P] = v := by
    rw [hε.variance_eq, variance_id_gaussianReal]
  have hmemε : MemLp ε 2 P := hε.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hmemβG : MemLp (fun ω ↦ β * (G ω : ℝ)) 2 P := by
    have : MemLp (fun x ↦ β * cnt x) 2 ν := MemLp.of_discrete
    exact hgeno.memLp_comp this
  have hindβG : IndepFun (fun ω ↦ β * (G ω : ℝ)) ε P :=
    hind.comp (φ := fun x ↦ β * cnt x) (ψ := id) (by fun_prop) measurable_id
  have hvarℓ : Var[ℓ; P] = 2 * q * (1 - q) * β ^ 2 + v := by
    have hℓ : ℓ = (fun ω ↦ β * (G ω : ℝ)) + ε := rfl
    rw [hℓ, hindβG.variance_add hmemβG hmemε, hvarβG, hvarε]
  refine ⟨hvarβG, hvarℓ, by rw [hvarβG, hvarℓ], fun h1 ↦ by rw [h1, div_one, hvarβG], ?_⟩
  rintro rfl T
  have hGm : Measurable fun ω ↦ (G ω : ℝ) := hcnt_meas.comp hgeno_meas
  have hℓm : Measurable ℓ := (hGm.const_mul β).add hε_meas
  have hcase : MeasurableSet {ω | T ≤ ℓ ω} := measurableSet_le measurable_const hℓm
  have hPA : ∀ A : Set (Bool × Bool), P.real (geno ⁻¹' A) = ν.real A := by
    intro A
    rw [← hgeno.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply hgeno_meas (Set.toFinite A).measurableSet]
  -- On a genotype class with `k` null alleles the liability is `β k + ε`, so the case event and
  -- the class are independent.
  have joint : ∀ (k : ℕ) (A : Set (Bool × Bool)), G ⁻¹' {k} = geno ⁻¹' A →
      P.real (G ⁻¹' {k} ∩ {ω | T ≤ ℓ ω}) =
        ν.real A * (1 - cdf (gaussianReal 0 1) (T - β * k)) := by
    intro k A hA
    have hAm : MeasurableSet A := (Set.toFinite A).measurableSet
    have hinter : G ⁻¹' {k} ∩ {ω | T ≤ ℓ ω} = geno ⁻¹' A ∩ ε ⁻¹' Set.Ici (T - β * k) := by
      ext ω
      have hiff : G ω = k ↔ geno ω ∈ A := by
        have h := congrArg (ω ∈ ·) hA
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
        exact Iff.of_eq h
      constructor
      · rintro ⟨hk, hT⟩
        have hk' : G ω = k := hk
        have hT' : T ≤ β * (G ω : ℝ) + ε ω := hT
        refine ⟨hiff.1 hk', ?_⟩
        change T - β * k ≤ ε ω
        rw [hk'] at hT'
        linarith
      · rintro ⟨hgA, hT⟩
        have hk' : G ω = k := hiff.2 hgA
        have hT' : T - β * k ≤ ε ω := hT
        refine ⟨hk', ?_⟩
        change T ≤ β * (G ω : ℝ) + ε ω
        rw [hk']
        linarith
    rw [measureReal_def, hinter, hind.measure_inter_preimage_eq_mul _ _ hAm measurableSet_Ici,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hPA,
      show ε ⁻¹' Set.Ici (T - β * k) = {ω | T - β * k ≤ ε ω} from rfl, measureReal_case hε,
      prevalence, cdf_gaussianReal_neg]
  have key : ∀ (k : ℕ) (A : Set (Bool × Bool)), G ⁻¹' {k} = geno ⁻¹' A → 0 < ν.real A →
      ∫ ω, caseInd ℓ T ω ∂P[|G ⁻¹' {k}] = 1 - cdf (gaussianReal 0 1) (T - β * k) := by
    intro k A hA hpos
    have hSm : MeasurableSet (G ⁻¹' {k}) := hA ▸ hgeno_meas (Set.toFinite A).measurableSet
    have hPS : P.real (G ⁻¹' {k}) = ν.real A := by rw [hA, hPA]
    rw [caseInd, integral_indicator_const _ hcase, smul_eq_mul, mul_one, measureReal_def,
      cond_apply hSm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← measureReal_def, joint k A hA, hPS, inv_mul_cancel_left₀ hpos.ne']
  have hA1 : G ⁻¹' {1} = geno ⁻¹' {(true, false), (false, true)} := by
    ext ω
    change (geno ω).1.toNat + (geno ω).2.toNat = 1 ↔
      geno ω ∈ ({(true, false), (false, true)} : Set _)
    generalize geno ω = x
    rcases x with ⟨_ | _, _ | _⟩ <;> simp
  have hA0 : G ⁻¹' {0} = geno ⁻¹' {(false, false)} := by
    ext ω
    change (geno ω).1.toNat + (geno ω).2.toNat = 0 ↔ geno ω ∈ ({(false, false)} : Set _)
    generalize geno ω = x
    rcases x with ⟨_ | _, _ | _⟩ <;> simp
  have hpos_tf : 0 < ν.real {(true, false)} := by
    rw [hmass, hpt, hpf]
    exact mul_pos hq0 (by linarith)
  have hν0 : ν.real {(false, false)} = (1 - q) ^ 2 := by
    rw [hmass, hpf]
    ring
  have h1 := key 1 _ hA1 (hpos_tf.trans_le (measureReal_mono (by simp)))
  have h0 := key 0 _ hA0 (by rw [hν0]; exact pow_pos (by linarith) 2)
  simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, sub_zero] at h1 h0
  -- The prevalence is that of non-carriers up to the carrier frequency `1 - (1 - q) ^ 2`.
  have hS0m : MeasurableSet (G ⁻¹' {0}) := hA0 ▸ hgeno_meas (measurableSet_singleton _)
  have hP0 : P.real (G ⁻¹' {0}) = (1 - q) ^ 2 := by rw [hA0, hPA, hν0]
  have hj0 := joint 0 _ hA0
  simp only [Nat.cast_zero, mul_zero, sub_zero, hν0] at hj0
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := {ω | T ≤ ℓ ω}) hS0m
  have hdiff_le : P.real ({ω | T ≤ ℓ ω} \ G ⁻¹' {0}) ≤ 1 - (1 - q) ^ 2 := by
    rw [← hP0, ← probReal_compl_eq_one_sub hS0m]
    exact measureReal_mono fun ω hω ↦ hω.2
  have hdiff_nonneg := measureReal_nonneg (μ := P) (s := {ω | T ≤ ℓ ω} \ G ⁻¹' {0})
  have hΦ0 := cdf_nonneg (gaussianReal 0 1) T
  have hΦ1 := cdf_le_one (gaussianReal 0 1) T
  have htotal : ∫ ω, caseInd ℓ T ω ∂P = P.real {ω | T ≤ ℓ ω} := by
    rw [caseInd, integral_indicator_const _ hcase, smul_eq_mul, mul_one]
  have hbound : |∫ ω, caseInd ℓ T ω ∂P - (1 - cdf (gaussianReal 0 1) T)| ≤ 1 - (1 - q) ^ 2 := by
    rw [htotal, ← hsplit, Set.inter_comm, hj0, abs_le]
    constructor <;> nlinarith
  refine ⟨h1, h0, hbound, hbound.trans (by nlinarith)⟩

end Domains.Biology.StatisticalGenetics.RareNullAlleleBurden
