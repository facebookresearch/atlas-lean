/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.MeasureTheory.Measure.PiWithDensity
public import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# Posterior latent factors in spatial multimodal probabilistic PCA

M. Chen, R. Cheng, J. He, J. Chen and J. Zhang, *SMOPCA: spatially aware dimension reduction
integrating multi-omics improves the efficiency of spatial domain detection*, Genome Biology
(2025), doi:10.1186/s13059-025-03576-9, Methods, equations (1)–(7).

A latent row is a vector over sites, not a vector over modalities. The prior is a product
**over rows**: Gaussian row marginals alone would not specify it. The site covariance is the
Gram matrix of the spatial kernel (the paper uses Matérn 3/2 by default); it must be strictly
positive definite on the sampled sites for the inverse-covariance formula below.

`spatialMultimodalPCAPosterior` proves the paper's Theorem 1. With orthonormal loadings the
powered likelihood is a constant times a product over latent rows of Gaussian tilts
`exp (-(c / 2) ‖z_l‖² + b_l ⬝ z_l)`, with `c = ∑ₖ αₖ / vₖ` and `b_l` the projected score, and
each tilted centered Gaussian prior is a constant multiple of the Gaussian with precision
`Σ⁻¹ + c I` and mean that precision's inverse applied to `b_l` (completing the square, with the
density formula `MetaMathlibExt.multivariateGaussian_eq_withDensity`).
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped ENNReal NNReal

namespace ProbabilityTheory.SpatialMultimodalPCA

/-- For strictly positive variance `v`, this is the conditional Lebesgue density of the observation
matrix given the latent rows: a product of Gaussian densities centered at the entries of `W Z`
(Lemma 1). At `v = 0`, the conditional law is a point mass at `W Z`, not the scalar-density
model used here. -/
noncomputable def observationDensity {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (v : ℝ≥0) (Y : Matrix (Fin m) (Fin n) ℝ) (z : Fin d → EuclideanSpace ℝ (Fin n)) : ℝ :=
  let Z := Matrix.of fun l i ↦ z l i
  ∏ j, ∏ i, gaussianPDFReal ((W * Z) j i) v (Y j i)

private theorem observationDensity_eq_frobenius {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (v : ℝ≥0) (Y : Matrix (Fin m) (Fin n) ℝ) (z : Fin d → EuclideanSpace ℝ (Fin n)) :
    let R := Y - W * (Matrix.of fun l i ↦ z l i)
    observationDensity W v Y z = ((Real.sqrt (2 * Real.pi * v))⁻¹) ^ (m * n) *
      Real.exp (-(∑ j, ∑ i, (R j i) ^ 2) / (2 * v)) := by
  dsimp only
  unfold observationDensity gaussianPDFReal
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  rw [← pow_mul, Nat.mul_comm n m]
  congr 2
  simp only [Matrix.sub_apply, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- For fixed observations and strictly positive noise variance in every modality, weight the
product prior on the latent rows by each modality's conditional likelihood raised to its own
power. The prior enters once, and the total mass is the evidence. If a variance is zero, this
construction does not condition on the corresponding noiseless observation. -/
noncomputable def weightedLatentJoint {K d n : ℕ} {m : Fin K → ℕ}
    (cov : Matrix (Fin n) (Fin n) ℝ) (W : ∀ k, Matrix (Fin (m k)) (Fin d) ℝ)
    (v : Fin K → ℝ≥0) (α : Fin K → ℝ) (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) :
    Measure (Fin d → EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 cov).withDensity fun z ↦
    ∏ k, (ENNReal.ofReal (observationDensity (W k) (v k) (Y k) z)) ^ (α k)

/-- The common posterior precision on sites: prior precision plus one weighted observation
precision per modality. -/
noncomputable def posteriorPrecision {K n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin K → ℝ≥0) (α : Fin K → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cov⁻¹ + (∑ k, α k / (v k : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- The information vector for row `l` is the weighted sum of the data projected onto the
`l`th loading column. The modality index is shared by its weight, variance, data and loading. -/
noncomputable def projectedScore {K d n : ℕ} {m : Fin K → ℕ}
    (W : ∀ k, Matrix (Fin (m k)) (Fin d) ℝ) (v : Fin K → ℝ≥0) (α : Fin K → ℝ)
    (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) (l : Fin d) : Fin n → ℝ :=
  ∑ k, (α k / (v k : ℝ)) • ((Y k).transpose.mulVec fun j ↦ W k j l)


section Tilt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Completing the square. -/
private theorem complete_square {S P : Matrix ι ι ℝ} (c : ℝ) (hP : P = S⁻¹ + c • 1)
    (hPu : IsUnit P.det) (hPs : Pᵀ = P) (b z : ι → ℝ) :
    -(z ⬝ᵥ S⁻¹ *ᵥ z) / 2 + (-(c / 2) * ∑ i, z i ^ 2 + ∑ i, b i * z i) =
      -((z - P⁻¹ *ᵥ b) ⬝ᵥ P *ᵥ (z - P⁻¹ *ᵥ b)) / 2 + (P⁻¹ *ᵥ b) ⬝ᵥ b / 2 := by
  set μ := P⁻¹ *ᵥ b with hμ
  have hPμ : P *ᵥ μ = b := by
    rw [hμ, mulVec_mulVec, mul_nonsing_inv _ hPu, one_mulVec]
  have hμP : μ ⬝ᵥ P *ᵥ z = b ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← hPs, vecMul_transpose, hPμ]
  have hPz : z ⬝ᵥ P *ᵥ z = z ⬝ᵥ S⁻¹ *ᵥ z + c * ∑ i, z i ^ 2 := by
    rw [hP, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp [dotProduct, sq]
  have hexp : (z - μ) ⬝ᵥ P *ᵥ (z - μ) =
      z ⬝ᵥ P *ᵥ z - z ⬝ᵥ P *ᵥ μ - μ ⬝ᵥ P *ᵥ z + μ ⬝ᵥ P *ᵥ μ := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have hbz : ∑ i, b i * z i = b ⬝ᵥ z := rfl
  rw [hexp, hPz, hPμ, hμP, hbz, dotProduct_comm z b, dotProduct_comm μ b]
  ring

/-- The Gaussian tilt `x ↦ exp (-(c / 2) ‖x‖² + b ⬝ x)` of one latent row. -/
private noncomputable def tilt (c : ℝ) (b : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c / 2) * ∑ i, x i ^ 2 + ∑ i, b i * x i))

omit [DecidableEq ι] in
private theorem measurable_tilt (c : ℝ) (b : ι → ℝ) : Measurable (tilt c b) := by
  unfold tilt
  exact (Continuous.measurable (by fun_prop)).ennreal_ofReal

private theorem measurable_pdf (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable fun x => ENNReal.ofReal (MetaMathlibExt.multivariateGaussianPDFReal μ S x) := by
  unfold MetaMathlibExt.multivariateGaussianPDFReal
  exact (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- A centered Gaussian with positive definite covariance `S`, tilted by
`exp (-(c / 2) ‖x‖² + b ⬝ x)` with `c > 0`, is a positive multiple of the Gaussian with
precision `P = S⁻¹ + c I` and mean `P⁻¹ b`. -/
private theorem withDensity_tilt {S : Matrix ι ι ℝ} (hS : S.PosDef) {c : ℝ} (hc : 0 < c)
    (b : ι → ℝ) :
    ∃ K : ℝ, 0 < K ∧ (multivariateGaussian 0 S).withDensity (tilt c b) =
      ENNReal.ofReal K •
        multivariateGaussian (toLp 2 ((S⁻¹ + c • 1)⁻¹ *ᵥ b)) (S⁻¹ + c • 1)⁻¹ := by
  set P := S⁻¹ + c • (1 : Matrix ι ι ℝ) with hP
  have hPd : P.PosDef := hS.inv.add (PosDef.one.smul hc)
  have hPu : IsUnit P.det := hPd.det_pos.ne'.isUnit
  have hPs : Pᵀ = P := by
    have h := hPd.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hPinv : P⁻¹.PosDef := hPd.inv
  set μ := P⁻¹ *ᵥ b with hμ
  refine ⟨(√S.det)⁻¹ * √P⁻¹.det * Real.exp (μ ⬝ᵥ b / 2), ?_, ?_⟩
  · have h1 := Real.sqrt_pos.2 hS.det_pos
    have h2 := Real.sqrt_pos.2 hPinv.det_pos
    positivity
  rw [MetaMathlibExt.multivariateGaussian_eq_withDensity 0 hS,
    MetaMathlibExt.multivariateGaussian_eq_withDensity _ hPinv,
    ← withDensity_mul _ (measurable_pdf _ _) (measurable_tilt c b),
    ← withDensity_smul _ (measurable_pdf _ _)]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, tilt]
  have h1 := Real.sqrt_pos.2 hS.det_pos
  have h2 := Real.sqrt_pos.2 hPinv.det_pos
  rw [← ENNReal.ofReal_mul (by unfold MetaMathlibExt.multivariateGaussianPDFReal; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold MetaMathlibExt.multivariateGaussianPDFReal
  rw [nonsing_inv_nonsing_inv _ hPu]
  simp only [sub_zero, ofLp_sub]
  have key := complete_square c hP hPu hPs b (ofLp x)
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add, key, Real.exp_add]
  field_simp
  exact mul_comm _ _

end Tilt

section Likelihood

/-- With orthonormal loadings, the squared Frobenius residual splits into the data term, a
cross term linear in each latent row, and the squared norm of the latent matrix. -/
private theorem sum_sq_sub_mul {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (hW : Wᵀ * W = 1)
    (Y : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    ∑ j, ∑ i, ((Y - W * Z) j i) ^ 2 =
      ∑ j, ∑ i, (Y j i) ^ 2 - 2 * ∑ l, ∑ i, Z l i * (Yᵀ *ᵥ fun j ↦ W j l) i +
        ∑ l, ∑ i, (Z l i) ^ 2 := by
  have hWW : ∀ l l', ∑ j, W j l * W j l' = if l = l' then 1 else 0 := by
    intro l l'
    have h := congrFun (congrFun hW l) l'
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hcross : ∑ j, ∑ i, Y j i * (W * Z) j i =
      ∑ l, ∑ i, Z l i * (Yᵀ *ᵥ fun j ↦ W j l) i := by
    have e1 : ∀ j i, Y j i * (W * Z) j i = ∑ l, Y j i * W j l * Z l i := by
      intro j i
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∀ l i, Z l i * (Yᵀ *ᵥ fun j ↦ W j l) i = ∑ j, Y j i * W j l * Z l i := by
      intro l i
      simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1, e2]
    calc ∑ j, ∑ i, ∑ l, Y j i * W j l * Z l i
        = ∑ j, ∑ l, ∑ i, Y j i * W j l * Z l i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l, ∑ j, ∑ i, Y j i * W j l * Z l i := Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, Y j i * W j l * Z l i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hcol : ∀ i, ∑ j, ((W * Z) j i) ^ 2 = ∑ l, (Z l i) ^ 2 := by
    intro i
    have e : ∀ j, ((W * Z) j i) ^ 2 = ∑ l, ∑ l', Z l i * Z l' i * (W j l * W j l') := by
      intro j
      rw [Matrix.mul_apply, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
    simp_rw [e]
    calc ∑ j, ∑ l, ∑ l', Z l i * Z l' i * (W j l * W j l')
        = ∑ l, ∑ j, ∑ l', Z l i * Z l' i * (W j l * W j l') := Finset.sum_comm
      _ = ∑ l, ∑ l', ∑ j, Z l i * Z l' i * (W j l * W j l') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l, ∑ l', Z l i * Z l' i * (if l = l' then 1 else 0) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
          rw [← Finset.mul_sum, hWW]
      _ = ∑ l, (Z l i) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [sq]
  have hquad : ∑ j, ∑ i, ((W * Z) j i) ^ 2 = ∑ l, ∑ i, (Z l i) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [hcol]
    exact Finset.sum_comm
  calc ∑ j, ∑ i, ((Y - W * Z) j i) ^ 2
      = ∑ j, ∑ i, ((Y j i) ^ 2 - 2 * (Y j i * (W * Z) j i) + ((W * Z) j i) ^ 2) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [Matrix.sub_apply]; ring
    _ = ∑ j, ∑ i, (Y j i) ^ 2 - 2 * ∑ j, ∑ i, Y j i * (W * Z) j i +
          ∑ j, ∑ i, ((W * Z) j i) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [hcross, hquad]

end Likelihood

section Density

/-- The weighted likelihood of the latent rows is a positive constant times a product over rows
of Gaussian tilts with precision `∑ₖ αₖ / vₖ` and linear coefficient the projected score. -/
private theorem prod_rpow_observationDensity {K d n : ℕ} {m : Fin K → ℕ}
    (W : ∀ k, Matrix (Fin (m k)) (Fin d) ℝ) (hW : ∀ k, (W k)ᵀ * W k = 1) (v : Fin K → ℝ≥0)
    (hv : ∀ k, 0 < v k) (α : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin d → EuclideanSpace ℝ (Fin n),
      ∏ k, (ENNReal.ofReal (observationDensity (W k) (v k) (Y k) z)) ^ (α k) =
        ENNReal.ofReal C * ∏ l, tilt (∑ k, α k / (v k : ℝ)) (projectedScore W v α Y l) (z l) := by
  set A : Fin K → ℝ := fun k => ((Real.sqrt (2 * Real.pi * v k))⁻¹) ^ (m k * n) with hA
  have hA0 : ∀ k, 0 < A k := fun k => by
    have : 0 < (v k : ℝ) := hv k
    simp only [hA]; positivity
  set C0 : ℝ := ∑ k, (-(∑ j, ∑ i, (Y k j i) ^ 2) / (2 * v k)) * α k with hC0
  refine ⟨(∏ k, A k ^ α k) * Real.exp C0, by
    have := fun k => Real.rpow_pos_of_pos (hA0 k) (α k)
    exact mul_pos (Finset.prod_pos fun k _ => this k) (Real.exp_pos _), fun z => ?_⟩
  set Z : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun l i ↦ z l i with hZ
  have hobs : ∀ k, observationDensity (W k) (v k) (Y k) z =
      A k * Real.exp (-(∑ j, ∑ i, ((Y k - W k * Z) j i) ^ 2) / (2 * v k)) :=
    fun k => observationDensity_eq_frobenius (W k) (v k) (Y k) z
  have hobs0 : ∀ k, 0 ≤ observationDensity (W k) (v k) (Y k) z := fun k => by
    rw [hobs]; exact mul_nonneg (hA0 k).le (Real.exp_pos _).le
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (hobs0 _) (hα _).le]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (hobs0 k) _)]
  simp only [tilt]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun k _ =>
      (Real.rpow_pos_of_pos (hA0 k) _).le) (Real.exp_pos _).le)]
  congr 1
  simp_rw [hobs, Real.mul_rpow (hA0 _).le (Real.exp_pos _).le, ← Real.exp_mul]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
  congr 2
  -- the exponents
  set c : ℝ := ∑ k, α k / (v k : ℝ) with hc
  set Q : ℝ := ∑ l, ∑ i, (z l i) ^ 2 with hQ
  set X : Fin K → ℝ := fun k => ∑ l, ∑ i, z l i * ((Y k)ᵀ *ᵥ fun j ↦ W k j l) i with hX
  have hSS : ∀ k, ∑ j, ∑ i, ((Y k - W k * Z) j i) ^ 2 =
      ∑ j, ∑ i, (Y k j i) ^ 2 - 2 * X k + Q := by
    intro k
    rw [sum_sq_sub_mul (W k) (hW k) (Y k) Z]
    simp [hZ, hX, hQ]
  have hb : ∀ l i, projectedScore W v α Y l i =
      ∑ k, α k / (v k : ℝ) * ((Y k)ᵀ *ᵥ fun j ↦ W k j l) i := by
    intro l i
    simp [projectedScore, Finset.sum_apply]
  simp_rw [hSS, hb]
  have hv0 : ∀ k, (v k : ℝ) ≠ 0 := fun k => (NNReal.coe_pos.2 (hv k)).ne'
  have hterm : ∀ k, -(∑ j, ∑ i, (Y k j i) ^ 2 - 2 * X k + Q) / (2 * v k) * α k =
      -(∑ j, ∑ i, (Y k j i) ^ 2) / (2 * v k) * α k + α k / (v k : ℝ) * X k -
        α k / (v k : ℝ) / 2 * Q := fun k => by
    field_simp
    ring
  simp_rw [hterm]
  have hQsum : ∑ k, α k / (v k : ℝ) / 2 * Q = c / 2 * Q := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hc]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hQsum, ← hC0]
  have hcross : ∑ k, α k / (v k : ℝ) * X k =
      ∑ l, ∑ i, (∑ k, α k / (v k : ℝ) * ((Y k)ᵀ *ᵥ fun j ↦ W k j l) i) * z l i := by
    simp only [hX, Finset.mul_sum, Finset.sum_mul]
    calc ∑ k, ∑ l, ∑ i, α k / (v k : ℝ) * (z l i * ((Y k)ᵀ *ᵥ fun j ↦ W k j l) i)
        = ∑ l, ∑ k, ∑ i, α k / (v k : ℝ) * (z l i * ((Y k)ᵀ *ᵥ fun j ↦ W k j l) i) :=
          Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ k, α k / (v k : ℝ) * (z l i * ((Y k)ᵀ *ᵥ fun j ↦ W k j l) i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by ring
  rw [hcross, Finset.sum_add_distrib, ← Finset.mul_sum, hQ]
  ring

end Density


/-- Scaling each factor of a product of probability measures by a finite constant scales the
product by the product of the constants. -/
private theorem pi_smul_measure {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : (i : ι) → Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  classical
  have (i : ι) : IsFiniteMeasure (c i • μ i) := ⟨by simpa using lt_top_iff_ne_top.mpr (hc i)⟩
  refine Measure.pi_eq fun t ht => ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Chen et al., Theorem 1: after normalizing the powered observation densities against the
product spatial Gaussian prior, the latent rows are independent Gaussians. Their common
covariance is the inverse of the updated precision and each mean is that covariance applied
to its own projected score. In the paper's notation `P = 2A`. Substitution of fitted parameters
gives the reported posterior mean (equation (6)), not an existence claim for a fit. One
modality with unit weight recovers the untempered single-modality law (Corollary 1). -/
theorem spatialMultimodalPCAPosterior {S : Type*} {K d n : ℕ+} {m : Fin K → ℕ}
    (sites : Fin n → S) (kernel : S → S → ℝ)
    (hcov : (Matrix.of fun i j ↦ kernel (sites i) (sites j)).PosDef)
    (W : ∀ k : Fin K, Matrix (Fin (m k)) (Fin d) ℝ) (hW : ∀ k, (W k).transpose * W k = 1)
    (v : Fin K → ℝ≥0) (hv : ∀ k, 0 < v k) (α : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) :
    let cov := Matrix.of fun i j ↦ kernel (sites i) (sites j)
    let P := posteriorPrecision cov v α
    let μ := fun l : Fin d ↦ WithLp.toLp 2 (P⁻¹.mulVec (projectedScore W v α Y l))
    let joint := weightedLatentJoint cov W v α Y
    let evidence := joint Set.univ
    let posterior := evidence⁻¹ • joint
    0 < evidence ∧ evidence < ⊤ ∧ P.PosDef ∧ posterior Set.univ = 1 ∧
      posterior = Measure.pi (fun l ↦ multivariateGaussian (μ l) P⁻¹) ∧
      iIndepFun (fun l (z : Fin d → EuclideanSpace ℝ (Fin n)) ↦ z l) posterior ∧
      ∀ l, posterior.map (fun z ↦ z l) = multivariateGaussian (μ l) P⁻¹ ∧
        (∫ z, z l ∂posterior) = μ l := by
  intro cov P μ joint evidence posterior
  have : Nonempty (Fin K) := ⟨⟨0, K.pos⟩⟩
  set c : ℝ := ∑ k, α k / (v k : ℝ) with hc
  have hc0 : 0 < c :=
    Finset.sum_pos (fun k _ => div_pos (hα k) (NNReal.coe_pos.2 (hv k))) Finset.univ_nonempty
  have hP : P = cov⁻¹ + c • 1 := rfl
  have hPd : P.PosDef := hP ▸ hcov.inv.add (PosDef.one.smul hc0)
  obtain ⟨C, hC, hdens⟩ := prod_rpow_observationDensity W hW v hv α hα Y
  have ht := fun l => withDensity_tilt hcov hc0 (projectedScore W v α Y l)
  choose Kl hKl hKeq using ht
  have hKeq' : ∀ l, (multivariateGaussian 0 cov).withDensity (tilt c (projectedScore W v α Y l)) =
      ENNReal.ofReal (Kl l) • multivariateGaussian (μ l) P⁻¹ := hKeq
  have hσ : ∀ l, SigmaFinite ((multivariateGaussian 0 cov).withDensity
      (tilt c (projectedScore W v α Y l))) := fun l => by
    unfold tilt; infer_instance
  set E : ℝ≥0∞ := ENNReal.ofReal C * ∏ l, ENNReal.ofReal (Kl l) with hE
  have hjoint : joint = E • Measure.pi (fun l => multivariateGaussian (μ l) P⁻¹) := by
    change (Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 cov).withDensity
      (fun z ↦ ∏ k, (ENNReal.ofReal (observationDensity (W k) (v k) (Y k) z)) ^ (α k)) = _
    have hfun : (fun z : Fin d → EuclideanSpace ℝ (Fin n) ↦
        ∏ k, (ENNReal.ofReal (observationDensity (W k) (v k) (Y k) z)) ^ (α k)) =
        ENNReal.ofReal C • fun z ↦ ∏ l, tilt c (projectedScore W v α Y l) (z l) := by
      funext z
      rw [hdens z]
      rfl
    rw [hfun, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← Measure.pi_withDensity (fun l => measurable_tilt c _)]
    simp only [hKeq']
    rw [pi_smul_measure _ _ (fun l => ENNReal.ofReal_ne_top), smul_smul]
  have hE0 : E ≠ 0 := by
    rw [hE]
    refine mul_ne_zero (ENNReal.ofReal_pos.2 hC).ne' ?_
    exact Finset.prod_ne_zero_iff.2 fun l _ => (ENNReal.ofReal_pos.2 (hKl l)).ne'
  have hEtop : E ≠ ⊤ := by
    rw [hE]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun l _ => ENNReal.ofReal_ne_top)
  have hev : evidence = E := by
    change joint Set.univ = E
    rw [hjoint, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hpost : posterior = Measure.pi (fun l => multivariateGaussian (μ l) P⁻¹) := by
    change evidence⁻¹ • joint = _
    rw [hev, hjoint, smul_smul, ENNReal.inv_mul_cancel hE0 hEtop, one_smul]
  have hmarg : ∀ l, posterior.map (fun z ↦ z l) = multivariateGaussian (μ l) P⁻¹ := by
    intro l
    rw [hpost]
    exact (measurePreserving_eval _ l).map_eq
  refine ⟨hev ▸ pos_iff_ne_zero.2 hE0, hev ▸ lt_top_iff_ne_top.2 hEtop, hPd, ?_, hpost, ?_,
    fun l => ⟨hmarg l, ?_⟩⟩
  · rw [hpost]; exact measure_univ
  · rw [hpost]; exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · calc ∫ z, z l ∂posterior = ∫ x, x ∂(posterior.map fun z ↦ z l) :=
          (integral_map (μ := posterior) (φ := fun z : Fin d → EuclideanSpace ℝ (Fin n) ↦ z l)
            (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) (measurable_pi_apply l).aemeasurable
            (by fun_prop)).symm
      _ = μ l := by rw [hmarg l, integral_id_multivariateGaussian]

end ProbabilityTheory.SpatialMultimodalPCA
