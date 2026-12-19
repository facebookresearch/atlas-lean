/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Affine minimum mean-square-error estimation

For square-integrable real random vectors `X` and `Y` with positive definite observation
covariance, the slope is `Cov(X, Y) Cov(Y, Y)⁻¹` and the intercept matches the means.
This is an affine estimation result and needs no assumption on the joint law.

* `affineMMSE_orthogonality` gives a mean-zero residual uncorrelated with the observations.
* `affineMMSE_secondMoment_gap` and `affineMMSE_meanSquare_gap` give exact matrix and scalar
  risk decompositions, including the contribution of the intercept bias.
* `affineMMSE_secondMoment_sub_posSemidef` and `affineMMSE_meanSquare_le_and_eq_iff` give matrix
  minimality and uniqueness for the scalar risk, respectively.

## References

* B. D. O. Anderson and J. B. Moore, [*Optimal Filtering*][anderson-moore], §5.2,
  Theorems 2.1 and 2.3 (nonsingular case).

[anderson-moore]: https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

variable {Ω ι κ η : Type*} [MeasurableSpace Ω]

/-- Coordinatewise expectation of a random vector. -/
noncomputable def vectorMean (μ : Measure Ω) (X : Ω → ι → ℝ) : ι → ℝ :=
  fun i ↦ μ[fun ω ↦ X ω i]

/-- The cross-covariance matrix, with rows indexed by `X` and columns by `Y`.
For `X = Y` this is the usual covariance matrix. -/
noncomputable def crossCovariance (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; μ]

variable [Fintype κ]

/-- The error vector of the affine predictor with slope `A` and intercept `b`. -/
def affineResidual (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    Ω → ι → ℝ := fun ω ↦ X ω - (A *ᵥ Y ω + b)

/-- The affine MMSE slope `Cov(X, Y) Cov(Y, Y)⁻¹`; its optimality requires nonsingular observation
covariance. -/
noncomputable def slope [DecidableEq κ] (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ := crossCovariance μ X Y * (crossCovariance μ Y Y)⁻¹

/-- The intercept of the affine MMSE predictor, chosen to match the target mean. -/
noncomputable def intercept [DecidableEq κ] (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    ι → ℝ := vectorMean μ X - slope μ X Y *ᵥ vectorMean μ Y

variable {μ : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}

private theorem memLp_mulVec (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (A : Matrix ι κ ℝ) (i : ι) : MemLp (fun ω ↦ (A *ᵥ Y ω) i) 2 μ :=
  memLp_finsetSum _ fun j _ ↦ (hY j).const_mul (A i j)

variable [IsProbabilityMeasure μ]

private theorem memLp_affineResidual (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) (i : ι) :
    MemLp (fun ω ↦ affineResidual X Y A b ω i) 2 μ :=
  (hX i).sub ((memLp_mulVec hY A i).add (memLp_const (b i)))

private theorem mean_affineResidual (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    vectorMean μ (affineResidual X Y A b) = vectorMean μ X - (A *ᵥ vectorMean μ Y + b) := by
  funext i
  change μ[fun ω ↦ X ω i - ((A *ᵥ Y ω) i + b i)] =
    μ[fun ω ↦ X ω i] - ((A *ᵥ vectorMean μ Y) i + b i)
  have hA := memLp_mulVec hY A i
  have hAb : MemLp (fun ω ↦ (A *ᵥ Y ω) i + b i) 2 μ := hA.add (memLp_const (b i))
  rw [integral_sub ((hX i).integrable one_le_two) (hAb.integrable one_le_two),
    integral_add (hA.integrable one_le_two) (integrable_const (b i))]
  simp only [integral_const, probReal_univ, one_smul, Matrix.mulVec, dotProduct, vectorMean]
  rw [integral_finsetSum _ fun j _ ↦ ((hY j).const_mul (A i j)).integrable one_le_two]
  simp only [integral_const_mul]

private theorem crossCovariance_affineResidual_left {Z : Ω → η → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hZ : ∀ k, MemLp (fun ω ↦ Z ω k) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    crossCovariance μ (affineResidual X Y A b) Z =
      crossCovariance μ X Z - A * crossCovariance μ Y Z := by
  ext i k
  change cov[fun ω ↦ X ω i - ((A *ᵥ Y ω) i + b i), fun ω ↦ Z ω k; μ] =
    cov[fun ω ↦ X ω i, fun ω ↦ Z ω k; μ] - ∑ j, A i j * cov[fun ω ↦ Y ω j, fun ω ↦ Z ω k; μ]
  have hA := memLp_mulVec hY A i
  have hAb : MemLp (fun ω ↦ (A *ᵥ Y ω) i + b i) 2 μ := hA.add (memLp_const (b i))
  rw [covariance_fun_sub_left (hX i) hAb (hZ k),
    covariance_add_const_left (hA.integrable one_le_two)]
  change _ - cov[fun ω ↦ ∑ j, A i j * Y ω j, fun ω ↦ Z ω k; μ] = _
  rw [covariance_fun_sum_left (fun j ↦ (hY j).const_mul (A i j)) (hZ k)]
  simp only [covariance_const_mul_left]

omit [Fintype κ] in
private theorem crossCovariance_transpose (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    (crossCovariance μ X Y)ᵀ = crossCovariance μ Y X := by
  ext j i
  exact covariance_comm _ _

private theorem crossCovariance_affineResidual_right {Z : Ω → η → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hZ : ∀ k, MemLp (fun ω ↦ Z ω k) 2 μ) (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    crossCovariance μ Z (affineResidual X Y A b) =
      crossCovariance μ Z X - crossCovariance μ Z Y * Aᵀ := by
  rw [← crossCovariance_transpose μ (affineResidual X Y A b) Z,
    crossCovariance_affineResidual_left hX hY hZ, Matrix.transpose_sub, Matrix.transpose_mul,
    crossCovariance_transpose, crossCovariance_transpose]

/-- The matrix of uncentered second moments of a real random vector. -/
noncomputable def secondMoment (μ : Measure Ω) (R : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, R ω i * R ω j ∂μ

/-- The mean squared Euclidean length of a real random vector. -/
noncomputable def meanSquare [Fintype ι] (μ : Measure Ω) (R : Ω → ι → ℝ) : ℝ :=
  ∫ ω, ∑ i, (R ω i) ^ 2 ∂μ

private theorem secondMoment_eq_crossCovariance_add {R : Ω → ι → ℝ}
    (hR : ∀ i, MemLp (fun ω ↦ R ω i) 2 μ) :
    secondMoment μ R = crossCovariance μ R R + vecMulVec (vectorMean μ R) (vectorMean μ R) := by
  ext i j
  change (∫ ω, R ω i * R ω j ∂μ) =
    cov[fun ω ↦ R ω i, fun ω ↦ R ω j; μ] + vectorMean μ R i * vectorMean μ R j
  rw [covariance_eq_sub (hR i) (hR j)]
  simp only [vectorMean, sub_add_cancel, Pi.mul_apply]

omit [IsProbabilityMeasure μ] in
private theorem meanSquare_eq_trace_secondMoment [Fintype ι] {R : Ω → ι → ℝ}
    (hR : ∀ i, MemLp (fun ω ↦ R ω i) 2 μ) :
    meanSquare μ R = (secondMoment μ R).trace := by
  rw [meanSquare, integral_finsetSum _ fun i _ ↦ (hR i).integrable_sq]
  simp only [Matrix.trace, Matrix.diag, secondMoment, Matrix.of_apply, pow_two]

variable [DecidableEq κ]

omit [IsProbabilityMeasure μ] in
private theorem slope_mul_crossCovariance (hYY : (crossCovariance μ Y Y).PosDef) :
    slope μ X Y * crossCovariance μ Y Y = crossCovariance μ X Y := by
  exact Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hYY.isUnit)

/-- The optimal affine residual has mean zero and is uncorrelated with each coordinate of the
observation vector. The target and observation are coordinatewise square-integrable, and the
observation covariance is positive definite. -/
theorem affineMMSE_orthogonality (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef) :
    let R₀ := affineResidual X Y (slope μ X Y) (intercept μ X Y)
    vectorMean μ R₀ = 0 ∧ crossCovariance μ R₀ Y = 0 := by
  dsimp only
  constructor
  · rw [mean_affineResidual hX hY, intercept, add_sub_cancel, sub_self]
  · rw [crossCovariance_affineResidual_left hX hY hY, slope_mul_crossCovariance hYY, sub_self]

/-- For coordinatewise square-integrable target `X` and observation `Y` on a probability space
with positive definite observation covariance `S = Cov(Y, Y)`, the optimal affine residual
has covariance `Cov(X, X) - K Cov(Y, X)`, where `K = Cov(X, Y) S⁻¹`. -/
theorem crossCovariance_affineMMSE_residual (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef) :
    let K := slope μ X Y
    let R₀ := affineResidual X Y K (intercept μ X Y)
    crossCovariance μ R₀ R₀ = crossCovariance μ X X - K * crossCovariance μ Y X := by
  dsimp only
  rw [crossCovariance_affineResidual_right hX hY
    (memLp_affineResidual hX hY _ _), (affineMMSE_orthogonality hX hY hYY).2,
    Matrix.zero_mul, sub_zero, crossCovariance_affineResidual_left hX hY hX]

/-- **Affine MMSE matrix gap.** For square-integrable target and observation vectors and positive
 definite observation covariance `S`, the error second moment of any slope `A` and intercept `b`
 equals the error second moment at the affine optimum plus `(A - K) S (A - K)ᵀ` and the outer
 product of the mean error `E[X] - (A E[Y] + b)` with itself. Here `K = Cov(X, Y) S⁻¹`. -/
theorem affineMMSE_secondMoment_gap (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    let K := slope μ X Y
    let R₀ := affineResidual X Y K (intercept μ X Y)
    let bias := vectorMean μ X - (A *ᵥ vectorMean μ Y + b)
    secondMoment μ (affineResidual X Y A b) = secondMoment μ R₀ +
      (A - K) * crossCovariance μ Y Y * (A - K)ᵀ + vecMulVec bias bias := by
  let K := slope μ X Y
  let b₀ := intercept μ X Y
  let R₀ := affineResidual X Y K b₀
  let D := A - K
  let R := affineResidual X Y A b
  let bias := vectorMean μ X - (A *ᵥ vectorMean μ Y + b)
  change secondMoment μ R = secondMoment μ R₀ +
    D * crossCovariance μ Y Y * Dᵀ + vecMulVec bias bias
  have hR₀ := memLp_affineResidual hX hY K b₀
  obtain ⟨hmean, hcov⟩ := affineMMSE_orthogonality hX hY hYY
  change vectorMean μ R₀ = 0 at hmean
  change crossCovariance μ R₀ Y = 0 at hcov
  have hcov' : crossCovariance μ Y R₀ = 0 := by
    rw [← crossCovariance_transpose, hcov, Matrix.transpose_zero]
  have hR : R = affineResidual R₀ Y D (b - b₀) := by
    funext ω i
    simp only [R, R₀, D, affineResidual, Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply]
    ring
  have hgap : crossCovariance μ R R = crossCovariance μ R₀ R₀ +
      D * crossCovariance μ Y Y * Dᵀ := by
    conv_lhs => rw [hR]
    rw [crossCovariance_affineResidual_right hR₀ hY (memLp_affineResidual hR₀ hY _ _),
      crossCovariance_affineResidual_left hR₀ hY hR₀,
      crossCovariance_affineResidual_left hR₀ hY hY, hcov', hcov, Matrix.mul_zero, sub_zero,
      zero_sub, Matrix.neg_mul, sub_neg_eq_add]
  rw [secondMoment_eq_crossCovariance_add (memLp_affineResidual hX hY A b), hgap,
    mean_affineResidual hX hY, secondMoment_eq_crossCovariance_add hR₀, hmean]
  rw [Matrix.zero_vecMulVec, add_zero]

variable [Fintype ι]

/-- **Affine MMSE risk gap.** Let the target `X` and observation `Y` be coordinatewise
square-integrable on a probability space, with positive definite observation covariance
`S = Cov(Y, Y)`. The mean squared Euclidean error of an affine predictor with slope `A` and
intercept `b` is the optimal risk plus the trace of `(A - K) S (A - K)ᵀ` and the squared
length of the mean error `E[X] - (A E[Y] + b)`, where `K = Cov(X, Y) S⁻¹`. -/
theorem affineMMSE_meanSquare_gap (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    let K := slope μ X Y
    let R₀ := affineResidual X Y K (intercept μ X Y)
    let bias := vectorMean μ X - (A *ᵥ vectorMean μ Y + b)
    meanSquare μ (affineResidual X Y A b) = meanSquare μ R₀ +
      ((A - K) * crossCovariance μ Y Y * (A - K)ᵀ).trace + ∑ i, (bias i) ^ 2 := by
  dsimp only
  rw [meanSquare_eq_trace_secondMoment (memLp_affineResidual hX hY A b),
    meanSquare_eq_trace_secondMoment (memLp_affineResidual hX hY _ _),
    affineMMSE_secondMoment_gap hX hY hYY, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_vecMulVec]
  simp only [dotProduct, pow_two]

/-- For coordinatewise square-integrable target `X` and observation `Y` on a probability space
with positive definite observation covariance `S = Cov(Y, Y)`, the optimal affine risk is the
trace of `Cov(X, X) - K Cov(Y, X)`, where `K = Cov(X, Y) S⁻¹` is the affine MMSE slope. -/
theorem affineMMSE_meanSquare_optimal (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef) :
    let K := slope μ X Y
    meanSquare μ (affineResidual X Y K (intercept μ X Y)) =
      (crossCovariance μ X X - K * crossCovariance μ Y X).trace := by
  dsimp only
  have hR := memLp_affineResidual hX hY (slope μ X Y) (intercept μ X Y)
  rw [meanSquare_eq_trace_secondMoment hR, secondMoment_eq_crossCovariance_add hR,
    (affineMMSE_orthogonality hX hY hYY).1, Matrix.zero_vecMulVec, add_zero,
    crossCovariance_affineMMSE_residual hX hY hYY]

omit [DecidableEq κ] [Fintype ι] in
private theorem posSemidef_mul_mul_transpose {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (D : Matrix ι κ ℝ) : (D * S * Dᵀ).PosSemidef := by
  have hD : Dᴴ = Dᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  rw [← hD]
  exact hS.mul_mul_conjTranspose_same D

omit [Fintype ι] in
/-- For coordinatewise square-integrable target `X` and observation `Y` on a probability space
with positive definite observation covariance, the optimal affine predictor minimizes the error
second-moment matrix in the positive semidefinite order, not just its trace. -/
theorem affineMMSE_secondMoment_sub_posSemidef (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    let R₀ := affineResidual X Y (slope μ X Y) (intercept μ X Y)
    (secondMoment μ (affineResidual X Y A b) - secondMoment μ R₀).PosSemidef := by
  dsimp only
  rw [affineMMSE_secondMoment_gap hX hY hYY]
  rw [add_assoc, add_sub_cancel_left]
  refine (posSemidef_mul_mul_transpose hYY.posSemidef _).add ?_
  have hbias := Matrix.posSemidef_vecMulVec_self_star (vectorMean μ X - (A *ᵥ vectorMean μ Y + b))
  simpa only [star_trivial] using hbias

omit [DecidableEq κ] in
private theorem trace_mul_mul_transpose_eq_zero_iff {S : Matrix κ κ ℝ} (hS : S.PosDef)
    (D : Matrix ι κ ℝ) : (D * S * Dᵀ).trace = 0 ↔ D = 0 := by
  constructor
  · intro h
    have hPS := posSemidef_mul_mul_transpose hS.posSemidef D
    have hdiag := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hPS.diag_nonneg (i := i))).mp h
    ext i j
    by_contra hn
    have hi : D i ≠ 0 := fun hz ↦ hn (congrFun hz j)
    have hp := hS.dotProduct_mulVec_pos hi
    rw [star_trivial, Matrix.dotProduct_mulVec] at hp
    have hrow : (D * S * Dᵀ) i i = (D i ᵥ* S) ⬝ᵥ D i := by
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul]
      rfl
    exact hp.ne' (hrow ▸ hdiag i (Finset.mem_univ i))
  · rintro rfl
    simp only [Matrix.zero_mul, Matrix.trace_zero]

/-- For square-integrable target and observation vectors and positive definite observation
covariance, the affine MMSE slope and intercept attain the least mean squared error. Equality
holds only at those coefficients. -/
theorem affineMMSE_meanSquare_le_and_eq_iff (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hYY : (crossCovariance μ Y Y).PosDef)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    let K := slope μ X Y
    let b₀ := intercept μ X Y
    let r := meanSquare μ (affineResidual X Y A b)
    let r₀ := meanSquare μ (affineResidual X Y K b₀)
    r₀ ≤ r ∧ (r = r₀ ↔ A = K ∧ b = b₀) := by
  let K := slope μ X Y
  let c := vectorMean μ X - (A *ᵥ vectorMean μ Y + b)
  have htrace := (posSemidef_mul_mul_transpose hYY.posSemidef (A - K)).trace_nonneg
  have hsq : 0 ≤ ∑ i, (c i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  dsimp only
  rw [affineMMSE_meanSquare_gap hX hY hYY A b]
  refine ⟨by linarith only [htrace, hsq], ?_⟩
  constructor
  · intro h
    have ht : ((A - K) * crossCovariance μ Y Y * (A - K)ᵀ).trace = 0 := by
      linarith only [h, htrace, hsq]
    have hc : ∑ i, (c i) ^ 2 = 0 := by linarith only [h, htrace, hsq]
    have hA := sub_eq_zero.mp ((trace_mul_mul_transpose_eq_zero_iff hYY (A - K)).mp ht)
    have hb' : c = 0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (c j))).mp hc
        i (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      by_contra hne
      exact (sq_pos_of_ne_zero hne).ne' hi
    refine ⟨hA, ?_⟩
    change vectorMean μ X - (A *ᵥ vectorMean μ Y + b) = 0 at hb'
    rw [hA] at hb'
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using (sub_eq_zero.mp hb').symm)
  · rintro ⟨rfl, rfl⟩
    simp only [sub_self, Matrix.zero_mul, Matrix.trace_zero, add_zero, intercept,
      add_sub_cancel, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]

end MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
