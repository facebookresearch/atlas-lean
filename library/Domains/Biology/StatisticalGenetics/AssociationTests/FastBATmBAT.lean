/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.BurdenSKAT
public import MathlibExt.Probability.Distributions.CochranTheorem
public import MathlibExt.Analysis.Matrix.HermitianPseudoInverse
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

/-! # fastBAT and mBAT set tests from GWAS summary statistics

For a set of $m$ SNPs, such as a gene region, let $z \in \mathbb{R}^m$ be their GWAS $z$-scores
and $R$ their LD correlation matrix. Under the null hypothesis that no SNP of the set is associated
with the trait, $z \sim \mathcal{N}(0, R)$. The fastBAT statistic is $z^\top z$ and the mBAT
statistic is $z^\top R^- z$, with $R^-$ the pseudo-inverse of $R$ over its nonzero eigenvalues.
Both are quadratic forms of a Gaussian vector, whose laws are weighted sums of independent
$\chi^2_1$ variables.

## Main definitions

- `fastBAT`: $T_{\mathrm{fastBAT}}(z) = z^\top z$.
- `mBAT`: $T_{\mathrm{mBAT}}(z) = z^\top R^- z$.

## Main results

- `map_quadForm_multivariateGaussian_eq_weightedChiSq`: for $x \sim \mathcal{N}(0, V)$ and
  symmetric $A$, the law of $x^\top A x$ is the weighted chi-square law with weights the
  eigenvalues of $VA$.
- `map_fastBAT_multivariateGaussian`: under the null, $T_{\mathrm{fastBAT}}$ has the weighted
  chi-square law with weights the eigenvalues of $R$.
- `map_mBAT_multivariateGaussian`: $T_{\mathrm{mBAT}}(z) = \sum_{\lambda_i > 0}
  \lambda_i^{-1}(u_i^\top z)^2$ in an orthonormal eigenbasis of $R$, and under the null
  $T_{\mathrm{mBAT}} \sim \chi^2_p$ with $p$ the number of positive eigenvalues of $R$.

## Notes

The weighted chi-square law is `weightedChiSq`, the law of $\sum_j \lambda_j \xi_j^2$ for
independent standard normal $\xi_j$. As `multivariateGaussian 0 V` is the image of the standard
Gaussian $g$ under $g \mapsto V^{1/2} g$, a quadratic form $x^\top A x$ of
$x \sim \mathcal{N}(0, V)$ is the quadratic form of $g$ with matrix $(V^{1/2})^\top A V^{1/2}$, and
`stdGaussian_map_inner_eq_weightedChiSq` gives its law; for mBAT that matrix is the orthogonal
projection onto the range of $R$, and `pi_gaussianReal_map_sum_sq` turns its law into
$\chi^2_p$. The pseudo-inverse is `Matrix.spectralPseudoInverse`, the continuous functional
calculus of $x \mapsto x^{-1}$ with Lean's convention $0^{-1} = 0$. The chi-square law with $0$
degrees of freedom is the zero measure (`chiSquareMeasure`), so the mBAT law assumes $R \ne 0$.
The case $A = V^{-1}$ of the quadratic-form law for positive definite $V$, the chi-square law
with $m$ degrees of freedom (the source's Equation 2), is
`MathlibExt.Biology.PopulationGenetics.Admixture.map_quadForm_multivariateGaussian`.

Not stated here: the source's reading of mBAT as a test of a nonzero variance explained by the
SNPs (its Equation 4 and the substitution of marginal for joint effects, which hold only
approximately), its use in practice of the leading principal components of a reference LD
matrix, the approximations of fastBAT's $p$-value, and the combined test mBAT-combo.

## References

- A. Li, S. Liu, A. Bakshi, L. Jiang, W. Chen, Z. Zheng, P. F. Sullivan, P. M. Visscher,
  N. R. Wray, J. Yang and J. Zeng, "mBAT-combo: A more powerful test to detect gene-trait
  associations from GWAS data", The American Journal of Human Genetics 110(1) (2023), 30–43,
  doi:10.1016/j.ajhg.2022.12.006: Material and methods, the subsections "mBAT" (Equations 1–3
  and the pseudo-inverse of the LD matrix) and "The sum-$\chi^2$ strategy" (Equation 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder
open MathlibExt.Analysis.WeightedChiSquare (weightedChiSq)
open MathlibExt.Biology.StatisticalGenetics.BurdenSKAT (stdGaussian_map_inner_eq_weightedChiSq)
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)

namespace Domains.Biology.StatisticalGenetics.FastBATmBAT

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The fastBAT statistic.** For the vector $z \in \mathbb{R}^m$ of $z$-scores of the $m$ SNPs of
a set, $T_{\mathrm{fastBAT}}(z) = z^\top z = \sum_{i=1}^m z_i^2$.

Source: A. Li, S. Liu, A. Bakshi, L. Jiang, W. Chen, Z. Zheng, P. F. Sullivan,
P. M. Visscher, N. R. Wray, J. Yang and J. Zeng, "mBAT-combo: A more powerful test to detect
gene-trait associations from GWAS data", The American Journal of Human Genetics 110(1) (2023),
30–43, Material and methods, "The sum-$\chi^2$ strategy": Equation 5, the quadratic form of
the $z$-scores with the identity matrix, which fastBAT uses. -/
def fastBAT (z : EuclideanSpace ℝ m) : ℝ := ofLp z ⬝ᵥ ofLp z

/-- **The mBAT statistic.** For a real $m \times m$ matrix $R$ (the LD correlation matrix of the
$m$ SNPs of a set) and $z \in \mathbb{R}^m$, $T_{\mathrm{mBAT}}(z) = z^\top R^- z$. For symmetric
$R$ with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$,
$R^- = \sum_{\lambda_i \ne 0} \lambda_i^{-1} u_i u_i^\top$ (the continuous functional calculus of
$x \mapsto x^{-1}$, with $0^{-1} = 0$); for positive semidefinite $R$ this is the pseudo-inverse
$U D^{-1} U^\top$, with $D$ the diagonal matrix of the positive eigenvalues and $U$ the matrix of
their eigenvectors. For $R$ not symmetric, $R^- = 0$ and $T_{\mathrm{mBAT}} = 0$.

Source: A. Li, S. Liu, A. Bakshi, L. Jiang, W. Chen, Z. Zheng, P. F. Sullivan,
P. M. Visscher, N. R. Wray, J. Yang and J. Zeng, "mBAT-combo: A more powerful test to detect
gene-trait associations from GWAS data", The American Journal of Human Genetics 110(1) (2023),
30–43, Material and methods, "mBAT": Equation 3 and the pseudo-inverse of
the LD matrix. -/
noncomputable def mBAT (R : Matrix m m ℝ) (z : EuclideanSpace ℝ m) : ℝ :=
  quadForm (spectralPseudoInverse R) (ofLp z)

/-- A function of a symmetric matrix acts on its eigenvectors through the eigenvalues. -/
private theorem cfc_mulVec_eigenvectorBasis {R : Matrix m m ℝ} (hR : R.IsHermitian) (f : ℝ → ℝ)
    (j : m) : cfc f R *ᵥ ⇑(hR.eigenvectorBasis j) =
      f (hR.eigenvalues j) • ⇑(hR.eigenvectorBasis j) := by
  rw [hR.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, hR.star_eigenvectorUnitary_mulVec, diagonal_mulVec_single, mul_one,
    ← hR.eigenvectorUnitary_mulVec, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

/-- The weighted chi-square law with weights the indicator of a nonempty set `s` is the
chi-square law with `|s|` degrees of freedom. -/
private theorem weightedChiSq_indicator {s : Finset m} (hs : s.Nonempty) :
    weightedChiSq (fun j => if j ∈ s then (1 : ℝ) else 0) = chiSquareMeasure s.card := by
  rw [← pi_gaussianReal_map_sum_sq hs]
  unfold weightedChiSq
  congr 1
  funext ξ
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- A quadratic form of `N(0, V)` is the quadratic form of the standard Gaussian with matrix
`(V^{1/2})ᵀ B V^{1/2}`. -/
private theorem map_quad_multivariateGaussian (V B : Matrix m m ℝ) :
    (multivariateGaussian 0 V).map (fun x => ofLp x ⬝ᵥ B *ᵥ ofLp x) =
      (stdGaussian (EuclideanSpace ℝ m)).map
        (fun g => ⟪g, toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt V)ᴴ * B * CFC.sqrt V) g⟫) := by
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext g
  simp only [Function.comp_apply, zero_add, ofLp_toEuclideanCLM,
    EuclideanSpace.inner_eq_star_dotProduct]
  rw [star_trivial, dotProduct_comm _ (ofLp g), ← mulVec_mulVec, ← mulVec_mulVec,
    conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec (ofLp g), vecMul_transpose]

/-- The quadratic form of a function of a symmetric matrix, in its eigenbasis. -/
private theorem quad_cfc_eq_sum {R : Matrix m m ℝ} (hR : R.IsHermitian) (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ m) :
    ofLp z ⬝ᵥ cfc f R *ᵥ ofLp z =
      ∑ j, f (hR.eigenvalues j) * ⟪hR.eigenvectorBasis j, z⟫ ^ 2 := by
  have hv : cfc f R *ᵥ ofLp z =
      ∑ j, (⟪hR.eigenvectorBasis j, z⟫ * f (hR.eigenvalues j)) • ⇑(hR.eigenvectorBasis j) := by
    conv_lhs => rw [← (hR.eigenvectorBasis).sum_repr' z]
    simp only [ofLp_sum, ofLp_smul, mulVec_sum, mulVec_smul, cfc_mulVec_eigenvectorBasis,
      smul_smul]
  rw [hv, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ofLp z ⬝ᵥ ⇑(hR.eigenvectorBasis j) = ⟪hR.eigenvectorBasis j, z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [dotProduct_smul, smul_eq_mul, h]
  ring

/-- **Quadratic forms of a Gaussian vector.** Let $V$ be a positive semidefinite real $m \times m$
matrix with positive semidefinite square root $V^{1/2}$, let $A$ be a symmetric real $m \times m$
matrix, and let $\Lambda_1, \dots, \Lambda_m$ be the eigenvalues of the symmetric matrix
$(V^{1/2})^\top A V^{1/2}$. If $x \sim \mathcal{N}(0, V)$, then $x^\top A x$ has the law of
$\sum_{j=1}^m \Lambda_j \xi_j^2$ for independent standard normal $\xi_1, \dots, \xi_m$, and the
$\Lambda_j$ are the eigenvalues of $VA$ with multiplicity:
$\det(tI - VA) = \prod_j (t - \Lambda_j)$.

Source: A. Li, S. Liu, A. Bakshi, L. Jiang, W. Chen, Z. Zheng, P. F. Sullivan,
P. M. Visscher, N. R. Wray, J. Yang and J. Zeng, "mBAT-combo: A more powerful test to detect
gene-trait associations from GWAS data", The American Journal of Human Genetics 110(1) (2023),
30–43, Material and methods, "mBAT": Equation 1, stated there for
$x \sim \mathcal{N}(0, \Sigma)$ with the eigenvalues of $\Sigma A$ in descending order. -/
theorem map_quadForm_multivariateGaussian_eq_weightedChiSq {V A : Matrix m m ℝ}
    (hV : V.PosSemidef) (hA : A.IsHermitian) :
    (multivariateGaussian 0 V).map (fun x => quadForm A (ofLp x)) =
        weightedChiSq (isHermitian_conjTranspose_mul_mul (CFC.sqrt V) hA).eigenvalues ∧
      (V * A).charpoly = ∏ j, (Polynomial.X - Polynomial.C
        ((isHermitian_conjTranspose_mul_mul (CFC.sqrt V) hA).eigenvalues j)) := by
  set hB := isHermitian_conjTranspose_mul_mul (CFC.sqrt V) hA
  have hS : (CFC.sqrt V)ᴴ = CFC.sqrt V := (CFC.sqrt_nonneg V).isSelfAdjoint
  have hSS : CFC.sqrt V * CFC.sqrt V = V := CFC.sqrt_mul_sqrt_self V hV.nonneg
  refine ⟨?_, ?_⟩
  · exact (map_quad_multivariateGaussian V A).trans
      (stdGaussian_map_inner_eq_weightedChiSq _ hB.eigenvectorBasis _ hB.mulVec_eigenvectorBasis)
  · have hcp := hB.charpoly_eq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hcp
    rw [← hcp]
    conv_lhs => rw [← hSS, Matrix.mul_assoc, charpoly_mul_comm]
    rw [hS]

/-- **Null law of the fastBAT statistic.** Let $R$ be a positive semidefinite real $m \times m$
matrix with eigenvalues $\lambda_1, \dots, \lambda_m$. If $z \sim \mathcal{N}(0, R)$ (the
$z$-scores of the SNPs of a set under the null hypothesis, $R$ being their LD correlation matrix),
then $T_{\mathrm{fastBAT}}(z) = z^\top z$ has the law of $\sum_{i=1}^m \lambda_i \xi_i^2$ for
independent standard normal $\xi_1, \dots, \xi_m$.

Source: A. Li, S. Liu, A. Bakshi, L. Jiang, W. Chen, Z. Zheng, P. F. Sullivan,
P. M. Visscher, N. R. Wray, J. Yang and J. Zeng, "mBAT-combo: A more powerful test to detect
gene-trait associations from GWAS data", The American Journal of Human Genetics 110(1) (2023),
30–43, Material and methods, "The sum-$\chi^2$ strategy": Equation 5. -/
theorem map_fastBAT_multivariateGaussian {R : Matrix m m ℝ} (hR : R.PosSemidef) :
    (multivariateGaussian 0 R).map fastBAT = weightedChiSq hR.isHermitian.eigenvalues := by
  have h1 : (fastBAT : EuclideanSpace ℝ m → ℝ) =
      fun x => ofLp x ⬝ᵥ (1 : Matrix m m ℝ) *ᵥ ofLp x := by
    funext x
    simp [fastBAT]
  have hS : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg R).isSelfAdjoint
  have hSS : (CFC.sqrt R)ᴴ * 1 * CFC.sqrt R = R := by
    rw [hS, Matrix.mul_one, CFC.sqrt_mul_sqrt_self R hR.nonneg]
  rw [h1, map_quad_multivariateGaussian, hSS]
  exact stdGaussian_map_inner_eq_weightedChiSq _ hR.isHermitian.eigenvectorBasis _
    hR.isHermitian.mulVec_eigenvectorBasis

/-- **Null law of the mBAT statistic.** Let $R \ne 0$ be a positive semidefinite real
$m \times m$ matrix with eigenvalues $\lambda_1, \dots, \lambda_m$ and an orthonormal basis
$u_1, \dots, u_m$ of corresponding eigenvectors, and let $p$ be the number of positive eigenvalues
of $R$. Then $T_{\mathrm{mBAT}}(z) = \sum_{i : \lambda_i > 0} \lambda_i^{-1} (u_i^\top z)^2$ for
every $z \in \mathbb{R}^m$, and if $z \sim \mathcal{N}(0, R)$ (the $z$-scores of the SNPs of a set
under the null hypothesis), then $T_{\mathrm{mBAT}}(z)$ has the chi-square law with $p$ degrees of
freedom.

Source: A. Li, S. Liu, A. Bakshi, L. Jiang, W. Chen, Z. Zheng, P. F. Sullivan,
P. M. Visscher, N. R. Wray, J. Yang and J. Zeng, "mBAT-combo: A more powerful test to detect
gene-trait associations from GWAS data", The American Journal of Human Genetics 110(1) (2023),
30–43, Material and methods, "mBAT": Equation 3 and the pseudo-inverse of
the LD matrix with the chi-square law of $p$ degrees of freedom. -/
theorem map_mBAT_multivariateGaussian {R : Matrix m m ℝ} (hR : R.PosSemidef) (hR0 : R ≠ 0) :
    (∀ z, mBAT R z = ∑ j ∈ Finset.univ.filter (fun j => 0 < hR.isHermitian.eigenvalues j),
        (hR.isHermitian.eigenvalues j)⁻¹ * ⟪hR.isHermitian.eigenvectorBasis j, z⟫ ^ 2) ∧
      (multivariateGaussian 0 R).map (mBAT R) =
        chiSquareMeasure (Finset.univ.filter (fun j => 0 < hR.isHermitian.eigenvalues j)).card := by
  set hH := hR.isHermitian
  refine ⟨fun z => ?_, ?_⟩
  · rw [mBAT, spectralPseudoInverse, quadForm, quad_cfc_eq_sum hH, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · have h0 : hH.eigenvalues j = 0 := le_antisymm (not_lt.mp hj) (hR.eigenvalues_nonneg j)
      simp [h0]
  · have hS : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg R).isSelfAdjoint
    have hsq : CFC.sqrt R = cfc Real.sqrt R := by
      rw [CFC.sqrt_eq_real_sqrt R hR.nonneg, cfcₙ_eq_cfc]
    have hb : ∀ j, ((CFC.sqrt R)ᴴ * cfc (fun x : ℝ => x⁻¹) R * CFC.sqrt R) *ᵥ
        ⇑(hH.eigenvectorBasis j) =
        (if hH.eigenvalues j = 0 then (0 : ℝ) else 1) • ⇑(hH.eigenvectorBasis j) := by
      intro j
      rw [hS, hsq, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [mulVec_smul, cfc_mulVec_eigenvectorBasis, smul_smul]
      congr 1
      have hnn := hR.eigenvalues_nonneg j
      split_ifs with h0
      · simp [h0]
      · have hsq' : Real.sqrt (hH.eigenvalues j) * Real.sqrt (hH.eigenvalues j) =
            hH.eigenvalues j := Real.mul_self_sqrt hnn
        field_simp
        nlinarith [hsq']
    have hmBAT : (mBAT R : EuclideanSpace ℝ m → ℝ) =
        fun x => ofLp x ⬝ᵥ cfc (fun x : ℝ => x⁻¹) R *ᵥ ofLp x := by
      funext x
      rw [mBAT, spectralPseudoInverse, quadForm]
    rw [hmBAT, map_quad_multivariateGaussian,
      stdGaussian_map_inner_eq_weightedChiSq _ hH.eigenvectorBasis _ hb]
    set s := Finset.univ.filter (fun j => 0 < hH.eigenvalues j) with hsdef
    have hs : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      apply hR0
      rw [← hH.eigenvalues_eq_zero_iff]
      funext j
      exact le_antisymm (not_lt.mp (h (Finset.mem_univ j))) (hR.eigenvalues_nonneg j)
    have hlam : (fun j => if hH.eigenvalues j = 0 then (0 : ℝ) else 1) =
        fun j => if j ∈ s then 1 else 0 := by
      funext j
      have hnn := hR.eigenvalues_nonneg j
      by_cases h0 : hH.eigenvalues j = 0
      · simp [hsdef, h0]
      · simp [hsdef, h0, lt_of_le_of_ne hnn (Ne.symm h0)]
    rw [hlam, weightedChiSq_indicator hs]

end Domains.Biology.StatisticalGenetics.FastBATmBAT
