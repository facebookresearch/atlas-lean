/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREMLREML
public import MathlibExt.Probability.Moments.CovarianceMatrix
import Mathlib.Tactic.Ring

/-!
# Variance and covariance in relatedness disequilibrium regression (RDR)

The additive phenotype has a direct genetic component `D`, an environmental component `E`
associated with parental genotype (including genetic nurture), and a residual `ε`. The scalar
variance identity allows correlation between `D` and `E`. The matrix identity gives the RDR
covariance under explicit second-moment assumptions, with arbitrary residual covariance.
The working model with spherical residuals and no parental terms is GREML.

The conventions are those of the ATLAS page *RDR variance decomposition and covariance model*.
The page credits A. I. Young et al., *Relatedness disequilibrium regression estimates heritability
without environmental bias*, Nature Genetics (2018), equations (1) and (2) (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory CDIS

namespace MathlibExt.Biology.StatisticalGenetics.RelatednessDisequilibrium

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a measure `μ` and real functions `D` and `Y`, the ratio `Var(D) / Var(Y)`. Under a
probability law with square-integrable direct component `D` and phenotype `Y` of positive
variance, this is direct heritability. Real variance assigns zero to infinite variance and the
ratio is zero whenever its denominator is zero.

Source: ATLAS, *RDR variance decomposition and covariance model*, variance decomposition. -/
noncomputable def directHeritability (D Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Var[D; μ] / Var[Y; μ]

/-- For square-integrable direct, environmental and residual components on a probability space,
if the residual is uncorrelated with each of the other components, the variance of the additive
phenotype is the sum of the three variances plus twice the direct–environment covariance.

Source: ATLAS, *RDR variance decomposition and covariance model*, variance decomposition. -/
theorem variance_decomposition [IsProbabilityMeasure μ] {D E ε : Ω → ℝ}
    (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) (hε : MemLp ε 2 μ)
    (hDε : cov[D, ε; μ] = 0) (hEε : cov[E, ε; μ] = 0) :
    Var[D + E + ε; μ] = Var[D; μ] + Var[E; μ] + 2 * cov[D, E; μ] + Var[ε; μ] := by
  rw [variance_add (hD.add hE) hε, variance_add hD hE, covariance_add_left hD hE hε, hDε, hEε]
  ring

/-- On a probability space, let the direct, environmental and residual components be square
integrable, with the residual uncorrelated with both other components. Direct heritability of
the additive phenotype is the direct variance divided by the sum of the component variances
and twice the direct–environment covariance, with value zero for a zero denominator. -/
theorem directHeritability_add [IsProbabilityMeasure μ] {D E ε : Ω → ℝ}
    (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) (hε : MemLp ε 2 μ)
    (hDε : cov[D, ε; μ] = 0) (hEε : cov[E, ε; μ] = 0) :
    directHeritability D (D + E + ε) μ =
      Var[D; μ] / (Var[D; μ] + Var[E; μ] + 2 * cov[D, E; μ] + Var[ε; μ]) := by
  rw [directHeritability, variance_decomposition hD hE hε hDε hEε]

/-- The RDR covariance formula `v_g R + v_e P + c C + S` for real square matrices on the
same index set. `R` describes realized identity-by-descent relatedness, `P` parental relatedness
and `C` the symmetrized relatedness of each individual to the other's parents. `S` is the residual
covariance. The direct and environmental variances are `v_g` and `v_e`; `c` denotes **twice**
the direct–environment covariance under unit diagonal normalization. The expression is defined
for arbitrary real coefficients and matrices, without a positive semidefiniteness requirement.

Source: ATLAS, *RDR variance decomposition and covariance model*, RDR covariance model. -/
noncomputable def rdrCov (R P C S : Matrix ι ι ℝ) (vg ve c : ℝ) : Matrix ι ι ℝ :=
  vg • R + ve • P + c • C + S

/-- Let the direct, environmental and residual components for each individual be square
integrable on a common probability space. Suppose the direct and environmental covariance
matrices are `vg R` and `ve P`, respectively, and the two direct–environment cross-covariances
for each pair sum to `c Cᵢⱼ`. If every residual is uncorrelated with every
direct and environmental component, the additive phenotype has RDR covariance with the actual
residual covariance matrix. No independence between residuals is required. -/
theorem covMatrix_eq_rdrCov [IsProbabilityMeasure μ] {D E ε : ι → Ω → ℝ}
    {R P C : Matrix ι ι ℝ} {vg ve c : ℝ}
    (hD : ∀ i, MemLp (D i) 2 μ) (hE : ∀ i, MemLp (E i) 2 μ) (hε : ∀ i, MemLp (ε i) 2 μ)
    (hDD : covMatrix D μ = vg • R) (hEE : covMatrix E μ = ve • P)
    (hDE : ∀ i j, cov[D i, E j; μ] + cov[D j, E i; μ] = c * C i j)
    (hDε : ∀ i j, cov[D i, ε j; μ] = 0) (hEε : ∀ i j, cov[E i, ε j; μ] = 0) :
    covMatrix (D + E + ε) μ = rdrCov R P C (covMatrix ε μ) vg ve c := by
  rw [rdrCov, ← hDD, ← hEE]
  ext i j
  have h (k : ι) := (hD k).add (hE k)
  simp only [covMatrix, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [covariance_add_left (h i) (hε i) ((h j).add (hε j)),
    covariance_add_right (h i) (h j) (hε j), covariance_add_right (hε i) (h j) (hε j),
    covariance_comm (ε i) (D j + E j), covariance_add_left (hD j) (hE j) (hε i),
    covariance_add_left (hD i) (hE i) (hε j), hDε, hEε, hDε, hEε,
    covariance_add_left (hD i) (hE i) (h j), covariance_add_right (hD i) (hD j) (hE j),
    covariance_add_right (hE i) (hD j) (hE j), covariance_comm (E i) (D j), ← hDE i j]
  ring

/-- With unit diagonal entries at `i` in all three relatedness matrices, the RDR diagonal
matches the phenotypic variance of square-integrable components on a probability space with
uncorrelated residual exactly when the cross coefficient is twice the direct–environment
covariance. The two variance coefficients and the residual diagonal are the component variances. -/
theorem rdrCov_diag_eq_variance_iff [IsProbabilityMeasure μ] {D E ε : Ω → ℝ}
    (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) (hε : MemLp ε 2 μ)
    (hDε : cov[D, ε; μ] = 0) (hEε : cov[E, ε; μ] = 0)
    {R P C S : Matrix ι ι ℝ} (i : ι) (hR : R i i = 1) (hP : P i i = 1) (hC : C i i = 1)
    (hS : S i i = Var[ε; μ]) (c : ℝ) :
    rdrCov R P C S Var[D; μ] Var[E; μ] c i i = Var[D + E + ε; μ] ↔ c = 2 * cov[D, E; μ] := by
  simp [rdrCov, hR, hP, hC, hS, variance_decomposition hD hE hε hDε hEε]

/-- Relatedness disequilibrium `R − P / 2` for realized and parental relatedness matrices `R`
and `P`. This algebraic definition applies entrywise to all pairs, without a pedigree assumption.

Source: ATLAS, *RDR variance decomposition and covariance model*, relatedness disequilibrium. -/
noncomputable def disequilibrium (R P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  R - (1 / 2 : ℝ) • P

/-- Replacing realized relatedness by relatedness disequilibrium in the RDR formula leaves its
coefficient `vg` unchanged and shifts the parental coefficient from `ve` to `ve + vg / 2`.
This identity holds for arbitrary real matrices and coefficients. -/
theorem rdrCov_eq_disequilibrium (R P C S : Matrix ι ι ℝ) (vg ve c : ℝ) :
    rdrCov R P C S vg ve c = vg • disequilibrium R P + (ve + vg / 2) • P + c • C + S := by
  ext i j
  simp only [rdrCov, disequilibrium, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- With residual covariance `s I` and zero parental and cross coefficients, the RDR formula
is the GREML covariance with relationship matrix `R` and variance parameters `(vg, s)`.
The equality holds for arbitrary real matrices and parameters.

Source: ATLAS, *RDR variance decomposition and covariance model*, expansion. -/
theorem rdrCov_eq_gremlCov [DecidableEq ι] (R P C : Matrix ι ι ℝ) (vg s : ℝ) :
    rdrCov R P C (s • (1 : Matrix ι ι ℝ)) vg 0 0 = GREMLREML.gremlCov R (vg, s) := by
  simp [rdrCov, GREMLREML.gremlCov]

end MathlibExt.Biology.StatisticalGenetics.RelatednessDisequilibrium
