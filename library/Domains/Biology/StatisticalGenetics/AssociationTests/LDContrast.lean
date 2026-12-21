/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.DominanceLD
public import MathlibExt.Probability.Distributions.ChiSquare

import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Composite linkage disequilibrium and the LD contrast test

The composite linkage disequilibrium of two biallelic loci adds the frequency of the two alleles
on one gamete to their frequency on the two different gametes of an individual, against the
product of the allele frequencies; the correlation of the additive genotype codings is the
composite linkage disequilibrium over the geometric mean of half the two genotype variances
(the page's formula; proved here under random union). For a diploid genotype under random union
of gametes these are the gametic linkage disequilibrium and the gametic correlation. The LD
contrast statistic compares the composite linkage disequilibrium of cases and of controls,
divided by the sum of their variances, which are positive by type; it
is nonnegative, it vanishes exactly when the two agree, and for independent normal estimates with
a common mean it has the chi-square law with one degree of freedom.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.LDContrast

open MathlibExt.Biology.StatisticalGenetics.DominanceLD
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Composite linkage disequilibrium.** For two biallelic loci $A$, $B$ with allele frequencies
$p(A)$ and $p(B)$, let $p_{AB}$ be the frequency of $A$ and $B$ on the same gamete and
$p_{A/B}$ their frequency on the two different gametes of an individual. The composite linkage
disequilibrium is

$$\mathrm{CLD} = p_{AB} + p_{A/B} - 2 p(A) p(B).$$

Their sum needs no phase: $p_{AB}$ alone does, but the two terms are read off an individual's
two gametes together.

Source: As defined on the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
def cld (pAB pAcrossB pA pB : ℝ) : ℝ := pAB + pAcrossB - 2 * pA * pB

/-- **Value of the composite linkage disequilibrium.** It is the sum of the same-gamete and
different-gamete frequencies $p_{AB}$ and $p_{A/B}$, less twice the product of the allele
frequencies $p(A)$ and $p(B)$.

Source: As defined on the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem cld_eq (pAB pAcrossB pA pB : ℝ) :
    cld pAB pAcrossB pA pB = pAB + pAcrossB - 2 * pA * pB := by
  rw [cld]

/-- **Genotype correlation from the composite linkage disequilibrium.** The page states that,
with allele frequencies $p(A) = p$ and $p(B) = q$ and Hardy–Weinberg disequilibria $D_A$ and
$D_B$ at the two loci, the correlation of the additive $0/1/2$ genotype codings satisfies

$$\hat r = \frac{\mathrm{CLD}}{\sqrt{(p(1-p) + D_A)(q(1-q) + D_B)}};$$

this is that formula, proved here under random union of gametes, where the genotype correlation
is the gametic correlation.
Its two arguments $s_A$ and $s_B$ are the factors under the
root, $p(1-p) + D_A$ and $q(1-q) + D_B$, each half the variance of a genotype coding, and they
are positive, so the root is of a positive number.

Source: As defined on the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
noncomputable def genotypeCorr (cldValue : ℝ) (sA sB : {x : ℝ // 0 < x}) : ℝ :=
  cldValue / Real.sqrt ((sA : ℝ) * sB)

/-- **Value of the genotype correlation.** With $s_A = p(1-p) + D_A$ and $s_B = q(1-q) + D_B$, it
is the composite linkage disequilibrium over the square root of
$(p(1-p) + D_A)(q(1-q) + D_B)$.

Source: As defined on the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem genotypeCorr_eq (cldValue : ℝ) (sA sB : {x : ℝ // 0 < x}) {pA pB dA dB : ℝ}
    (hA : (sA : ℝ) = pA * (1 - pA) + dA) (hB : (sB : ℝ) = pB * (1 - pB) + dB) :
    genotypeCorr cldValue sA sB =
      cldValue / Real.sqrt ((pA * (1 - pA) + dA) * (pB * (1 - pB) + dB)) := by
  rw [genotypeCorr, hA, hB]

section RandomUnionModel

variable (G : RandomUnion P)

/-- **The composite linkage disequilibrium of a genotype under random union of gametes is the
gametic linkage disequilibrium.** Take a diploid two-locus genotype under random union of
gametes, that is, with the two haplotypes $(X_1, Y_1)$ and $(X_2, Y_2)$ independent and
identically distributed. Take the same-gamete frequency $p_{AB}$ to be the mean of
$X_1 Y_1$ and $X_2 Y_2$ and the different-gamete frequency $p_{A/B}$ to be the mean of $X_1 Y_2$
and $X_2 Y_1$, where $(X_h, Y_h)$ are the allele codings of haplotype $h$. Then the composite
linkage disequilibrium equals $D = \mathrm{Cov}(X_1, Y_1)$, and also half the covariance of the
two additive genotype codings.

It follows from `RandomUnion.integral_addA_mul_addB` of
`MathlibExt.Biology.StatisticalGenetics.DominanceLD`, which gives that covariance as $2D$,
together with the identical distribution of the two haplotypes.

Source: Derived here from the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem cld_randomUnion_eq_ldD :
    cld (∫ ω, (G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) / 2 ∂P)
        (∫ ω, (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω) / 2 ∂P) G.freqA G.freqB =
      (∫ ω, G.addA ω * G.addB ω ∂P) / 2 ∧
      cld (∫ ω, (G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) / 2 ∂P)
        (∫ ω, (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω) / 2 ∂P) G.freqA G.freqB = G.ldD := by
  have h11 : Integrable (fun ω => G.x1 ω * G.y1 ω) P := G.memLp_x1.integrable_mul G.memLp_y1
  have h22 : Integrable (fun ω => G.x2 ω * G.y2 ω) P := G.memLp_x2.integrable_mul G.memLp_y2
  have h12 : Integrable (fun ω => G.x1 ω * G.y2 ω) P := G.memLp_x1.integrable_mul G.memLp_y2
  have h21 : Integrable (fun ω => G.x2 ω * G.y1 ω) P := G.memLp_x2.integrable_mul G.memLp_y1
  have hx1 : Integrable G.x1 P := G.memLp_x1.integrable (by norm_num)
  have hx2 : Integrable G.x2 P := G.memLp_x2.integrable (by norm_num)
  have hy1 : Integrable G.y1 P := G.memLp_y1.integrable (by norm_num)
  have hy2 : Integrable G.y2 P := G.memLp_y2.integrable (by norm_num)
  -- The haplotypes are identically distributed, so the second carries the same frequencies.
  have hx2p : (∫ ω, G.x2 ω ∂P) = G.freqA := ((G.ident.comp measurable_fst).integral_eq).symm
  have hy2q : (∫ ω, G.y2 ω ∂P) = G.freqB := ((G.ident.comp measurable_snd).integral_eq).symm
  -- The product of the centred genotype codings, expanded over the four haplotype pairs.
  have hpoint : ∀ ω, G.addA ω * G.addB ω =
      ((G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) + (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω)) -
        ((2 * G.freqB * (G.x1 ω + G.x2 ω) + 2 * G.freqA * (G.y1 ω + G.y2 ω)) -
          4 * (G.freqA * G.freqB)) := by
    intro ω
    simp only [RandomUnion.addA, RandomUnion.addB]
    ring
  have hA1 : Integrable (fun ω => G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) P := h11.add h22
  have hA2 : Integrable (fun ω => G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω) P := h12.add h21
  have hB1 : Integrable (fun ω => 2 * G.freqB * (G.x1 ω + G.x2 ω)) P :=
    (hx1.add hx2).const_mul _
  have hB2 : Integrable (fun ω => 2 * G.freqA * (G.y1 ω + G.y2 ω)) P :=
    (hy1.add hy2).const_mul _
  have hI1 : Integrable (fun ω => (G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) +
    (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω)) P := hA1.add hA2
  have hB12 : Integrable (fun ω => 2 * G.freqB * (G.x1 ω + G.x2 ω) +
    2 * G.freqA * (G.y1 ω + G.y2 ω)) P := hB1.add hB2
  have hI2 : Integrable (fun ω => (2 * G.freqB * (G.x1 ω + G.x2 ω) +
    2 * G.freqA * (G.y1 ω + G.y2 ω)) - 4 * (G.freqA * G.freqB)) P :=
    hB12.sub (integrable_const _)
  have hsum : (∫ ω, G.addA ω * G.addB ω ∂P) =
      ((∫ ω, G.x1 ω * G.y1 ω ∂P) + ∫ ω, G.x2 ω * G.y2 ω ∂P) +
        ((∫ ω, G.x1 ω * G.y2 ω ∂P) + ∫ ω, G.x2 ω * G.y1 ω ∂P) -
        4 * (G.freqA * G.freqB) :=
    calc (∫ ω, G.addA ω * G.addB ω ∂P)
        = ∫ ω, (((G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) +
              (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω)) -
            ((2 * G.freqB * (G.x1 ω + G.x2 ω) + 2 * G.freqA * (G.y1 ω + G.y2 ω)) -
              4 * (G.freqA * G.freqB))) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = (∫ ω, ((G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) +
              (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω)) ∂P) -
            ∫ ω, ((2 * G.freqB * (G.x1 ω + G.x2 ω) + 2 * G.freqA * (G.y1 ω + G.y2 ω)) -
              4 * (G.freqA * G.freqB)) ∂P := integral_sub hI1 hI2
      _ = ((∫ ω, G.x1 ω * G.y1 ω ∂P) + ∫ ω, G.x2 ω * G.y2 ω ∂P) +
            ((∫ ω, G.x1 ω * G.y2 ω ∂P) + ∫ ω, G.x2 ω * G.y1 ω ∂P) -
            4 * (G.freqA * G.freqB) := by
          rw [integral_add hA1 hA2, integral_add h11 h22, integral_add h12 h21,
            integral_sub hB12 (integrable_const _), integral_add hB1 hB2,
            integral_const_mul, integral_const_mul, integral_add hx1 hx2, integral_add hy1 hy2,
            integral_const, hx2p, hy2q, RandomUnion.freqA, RandomUnion.freqB]
          have huniv : P.real Set.univ = 1 := by
            simp [Measure.real, measure_univ]
          rw [huniv]
          ring
  have hhalf : cld (∫ ω, (G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) / 2 ∂P)
      (∫ ω, (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω) / 2 ∂P) G.freqA G.freqB =
      (∫ ω, G.addA ω * G.addB ω ∂P) / 2 := by
    rw [cld, hsum, integral_div, integral_div, integral_add h11 h22, integral_add h12 h21]
    ring
  exact ⟨hhalf, by rw [hhalf, G.integral_addA_mul_addB]; ring⟩

/-- **The genotype correlation of a genotype under random union of gametes is the gametic
correlation.** Take a diploid two-locus genotype under random union of gametes, that is, with
the two haplotypes $(X_1, Y_1)$ and $(X_2, Y_2)$ independent and identically distributed. Let
$D_A$ and $D_B$ be numbers with $p(1-p) + D_A = V_A$ and $q(1-q) + D_B = V_B$, the haplotype
variances of the two loci, and let the composite linkage disequilibrium be the gametic one, as it
is under random union of gametes. Then the genotype correlation is $D / \sqrt{V_A V_B}$, the
gametic correlation, which is also the correlation of the two additive genotype codings.

It follows from `RandomUnion.addCorr_eq` of
`MathlibExt.Biology.StatisticalGenetics.DominanceLD`, which gives that correlation of the
additive codings.

Source: Derived here from the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem genotypeCorr_randomUnion (sA sB : {x : ℝ // 0 < x}) {dA dB : ℝ}
    (hA : (sA : ℝ) = G.freqA * (1 - G.freqA) + dA) (hB : (sB : ℝ) = G.freqB * (1 - G.freqB) + dB)
    (hVA : G.freqA * (1 - G.freqA) + dA = G.varA)
    (hVB : G.freqB * (1 - G.freqB) + dB = G.varB) :
    genotypeCorr G.ldD sA sB =
      (∫ ω, G.addA ω * G.addB ω ∂P) /
        Real.sqrt ((∫ ω, G.addA ω ^ 2 ∂P) * ∫ ω, G.addB ω ^ 2 ∂P) := by
  rw [genotypeCorr, hA, hB, hVA, hVB, G.addCorr_eq]

end RandomUnionModel

/-- **The LD contrast statistic.** For composite-LD estimates $c_1$ in cases and $c_2$ in
controls, with positive variances $v_1$ and $v_2$, the statistic is

$$\chi^2 = \frac{(c_1 - c_2)^2}{v_1 + v_2}.$$

Source: As defined on the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
noncomputable def ldContrastStat (c₁ c₂ : ℝ) (v₁ v₂ : {x : ℝ // 0 < x}) : ℝ :=
  (c₁ - c₂) ^ 2 / ((v₁ : ℝ) + v₂)

/-- **Value of the LD contrast statistic.** It is $(c_1 - c_2)^2 / (v_1 + v_2)$, the squared
difference of the two composite-LD estimates $c_1$, $c_2$ over the sum of their variances
$v_1$, $v_2$.

Source: As defined on the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem ldContrastStat_eq (c₁ c₂ : ℝ) (v₁ v₂ : {x : ℝ // 0 < x}) :
    ldContrastStat c₁ c₂ v₁ v₂ = (c₁ - c₂) ^ 2 / ((v₁ : ℝ) + v₂) := by
  rw [ldContrastStat]

/-- **The LD contrast statistic is nonnegative:** $(c_1 - c_2)^2 / (v_1 + v_2) \ge 0$, the
variances $v_1$, $v_2$ being positive.

Source: Derived here from the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem ldContrastStat_nonneg (c₁ c₂ : ℝ) (v₁ v₂ : {x : ℝ // 0 < x}) :
    0 ≤ ldContrastStat c₁ c₂ v₁ v₂ := by
  rw [ldContrastStat]
  exact div_nonneg (sq_nonneg _) (by linarith [v₁.2, v₂.2])

/-- **The LD contrast statistic vanishes exactly at equal composite linkage disequilibrium:**
$(c_1 - c_2)^2 / (v_1 + v_2) = 0$ if and only if $c_1 = c_2$.

Source: Derived here from the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem ldContrastStat_eq_zero_iff (c₁ c₂ : ℝ) (v₁ v₂ : {x : ℝ // 0 < x}) :
    ldContrastStat c₁ c₂ v₁ v₂ = 0 ↔ c₁ = c₂ := by
  have hv : (0 : ℝ) < (v₁ : ℝ) + v₂ := by linarith [v₁.2, v₂.2]
  rw [ldContrastStat, div_eq_zero_iff, or_iff_left hv.ne', pow_eq_zero_iff two_ne_zero,
    sub_eq_zero]

omit [IsProbabilityMeasure P] in
/-- **The null law of the LD contrast statistic for normal estimates.** Let the composite-LD
estimates in cases and in controls be independent normal variables with a common mean $m$, the
null hypothesis of equal linkage disequilibrium, and positive variances $v_1$ and $v_2$. Then the
LD contrast statistic computed with these (known) variances has the chi-square law with one
degree of freedom. The page states this as the asymptotic null law of the estimated statistic;
with normal estimates the law is exact.

Source: Derived here from the [LD contrast test and composite linkage disequilibrium page](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/ld-contrast-tests-for-interaction/ld-contrast-test-and-composite-linkage-disequilibrium.md),
which credits [S. Zhang, W. Jiang, R. C. Ma and W. Yu, *Region-based interaction detection in
genome-wide case-control studies* (equations (1)-(5))][zhang2019region]
(not read; unverified). -/
theorem map_ldContrastStat {C₁ C₂ : Ω → ℝ} {m : ℝ} (v₁ v₂ : {x : ℝ // 0 < x})
    (hC₁ : HasLaw C₁ (gaussianReal m (v₁ : ℝ).toNNReal) P)
    (hC₂ : HasLaw C₂ (gaussianReal m (v₂ : ℝ).toNNReal) P) (hindep : IndepFun C₁ C₂ P) :
    P.map (fun ω => ldContrastStat (C₁ ω) (C₂ ω) v₁ v₂) = chiSquareMeasure 1 := by
  have hvpos : (0 : ℝ) < (v₁ : ℝ) + v₂ := by linarith [v₁.2, v₂.2]
  -- The difference of the two estimates is centred normal with variance `v₁ + v₂`.
  have hdiff : HasLaw (fun ω => C₁ ω - C₂ ω)
      (gaussianReal 0 ((v₁ : ℝ).toNNReal + (v₂ : ℝ).toNNReal)) P := by
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hindep.neg_right hC₁
      (gaussianReal_neg hC₂)
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun ω => C₁ ω - C₂ ω) = C₁ + (-C₂) by funext ω; simp [sub_eq_add_neg], hsum,
      add_neg_cancel]
  -- Dividing by the standard deviation gives a standard normal variable.
  have hnorm : HasLaw (fun ω => (C₁ ω - C₂ ω) / Real.sqrt ((v₁ : ℝ) + v₂))
      (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const hdiff (Real.sqrt ((v₁ : ℝ) + v₂))
    rw [zero_div] at h
    refine ⟨h.aemeasurable, ?_⟩
    rw [h.map_eq]
    congr 1
    refine NNReal.coe_injective ?_
    push_cast [Real.coe_toNNReal _ v₁.2.le, Real.coe_toNNReal _ v₂.2.le]
    rw [Real.sq_sqrt hvpos.le]
    exact div_self hvpos.ne'
  -- The statistic is the square of that standard normal variable.
  have hsq : (fun ω => ldContrastStat (C₁ ω) (C₂ ω) v₁ v₂) =
      (fun x : ℝ => x ^ 2) ∘ fun ω => (C₁ ω - C₂ ω) / Real.sqrt ((v₁ : ℝ) + v₂) := by
    funext ω
    rw [Function.comp_apply, div_pow, Real.sq_sqrt hvpos.le, ldContrastStat]
  rw [hsq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hnorm.aemeasurable, hnorm.map_eq,
    gaussianReal_map_sq]

end Domains.Biology.StatisticalGenetics.LDContrast
