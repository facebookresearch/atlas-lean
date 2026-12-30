/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Domains.Biology.StatisticalGenetics.ProximalContamination
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.GLM.Canonical
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import Mathlib.Data.Finset.Sort
import Domains.Biology.StatisticalGenetics.MendelianRandomization
import Mathlib.Tactic.FieldSimp

/-!
# REGENIE: stacked block ridge regression and leave-one-chromosome-out prediction

Level zero fits each consecutive block of markers for each penalty. Level one fits all
block predictors together. Both levels fit on the complement of the fold being predicted.
Chromosome exclusion masks coefficients *after* the fits and cross-validation, not before.
For a quantitative trait the standard normal is the comparison reference, not an asserted law
of the statistic. For a binary trait the score uses a fixed LOCO offset. The optional Firth
likelihood-ratio and saddlepoint corrections for rare or unbalanced cases concern calibration,
not the uncorrected score defined here.
-/

@[expose] public noncomputable section

namespace Domains.Biology.StatisticalGenetics.Regenie

open Matrix Finset MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.LeastSquares
open MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Probability.Statistics.GLM
open MathlibExt.Biology.StatisticalGenetics.ProximalContamination
open scoped NNReal

variable {n c m b r f : ℕ}

/-- Inputs for `n` individuals, `c` covariates, `m` standardized markers in `b` consecutive
blocks, `r` first-level penalties, and `f` nonempty folds. The grid values are heritabilities
(`h2`, not `h`). -/
structure Study (n c m b r f : ℕ) where
  /-- The covariate matrix. -/
  X : Matrix (Fin n) (Fin c) ℝ
  /-- Full column rank. -/
  fullRank : IsUnit (Xᵀ * X)
  /-- Positive residual degrees of freedom. -/
  df : c < n
  /-- Observed phenotype, coded as zero or one for a binary trait. -/
  y : Fin n → ℝ
  /-- Genotypes in genomic order. The model uses standardized columns. -/
  G : Matrix (Fin n) (Fin m) ℝ
  /-- There is at least one marker. -/
  markers : 0 < m
  /-- Block containing each marker. -/
  block : Fin m → Fin b
  /-- Blocks are consecutive. -/
  ordered : Monotone block
  /-- No empty block. -/
  covered : Function.Surjective block
  /-- Chromosome of each block. -/
  chromosome : Fin b → ℕ
  /-- Fold held out when predicting an individual. -/
  fold : Fin n → Fin f
  /-- Every fold contains an individual. -/
  represented : Function.Surjective fold
  /-- Each training complement contains a fold. -/
  folds : 2 ≤ f
  /-- Level-zero grid with at least two points. -/
  gridSize : 2 ≤ r
  /-- Level-zero SNP heritabilities. -/
  grid : Fin r → Set.Ioo (0 : ℝ) 1
  /-- Equally spaced from 0.01 to 0.99. -/
  spacing : ∀ j, (grid j : ℝ) = 1 / 100 + (98 / 100) * j.val / (r - 1 : ℝ)

/-- Rescale to unit variance, with divisor `n`. The zero-variance convention is zero. -/
def rescale (x : Fin n → ℝ) (i : Fin n) := x i / Real.sqrt (sampleVar x)

/-- Ridge penalty at heritability `h2`. Use the total marker count for `q` at level zero
and the number of stacked predictors at level one. -/
def penalty (q : ℕ) (h2 : Set.Ioo (0 : ℝ) 1) := (q : ℝ) * (1 - h2.val) / h2.val

/-- Restrict a design to a set of rows in increasing order. -/
def rows {ι : Type*} (A : Matrix (Fin n) ι ℝ) (s : Finset (Fin n)) : Matrix (Fin s.card) ι ℝ :=
  A.submatrix (s.orderEmbOfFin rfl) id

/-- Fit a ridge regression on just the selected individuals. -/
def fit {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ)
    (s : Finset (Fin n)) (lam : ℝ) : ι → ℝ :=
  ridgeEstimate (rows A s) (y ∘ s.orderEmbOfFin rfl) lam

/-- Every rescaled nonconstant column has variance one. This rescaling, unlike a z-score,
does not subtract a second intercept after covariate projection. This is `variance_affine`
with uniform weights and zero shift. -/
theorem rescale_unit {x : Fin n → ℝ} (hx : 0 < sampleVar x) : sampleVar (rescale x) = 1 := by
  have : Nonempty (Fin n) := by
    cases n with
    | zero => simp [sampleVar] at hx
    | succ => infer_instance
  have h := variance_affine (sum_inv_card_eq_one (ι := Fin n)) x (Real.sqrt (sampleVar x))⁻¹ 0
  simp only [add_zero, ← sampleVar_eq_variance, inv_pow, Real.sq_sqrt hx.le,
    inv_mul_cancel₀ hx.ne'] at h
  unfold rescale
  simpa only [div_eq_inv_mul] using h

/-- At either level the fitted coefficients minimize the penalized residual sum of squares
on the selected rows. The same estimate maximizes the Gaussian posterior for unit error
variance and independent prior variances `1 / λ`. More generally, error variance `v > 0` with
those same priors gives the penalty `v λ`, where `λ = q (1 - h2) / h2` and `q > 0`. -/
theorem fit_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix (Fin n) ι ℝ)
    (y : Fin n → ℝ) (s : Finset (Fin n)) {q : ℕ} (hq : 0 < q) (h2 : Set.Ioo (0 : ℝ) 1) :
    let lam := penalty q h2
    let z := y ∘ s.orderEmbOfFin rfl
    let τ := (Real.toNNReal lam)⁻¹
    IsMinOn (ridge (rows A s) z lam) Set.univ (fit A y s lam) ∧
    IsMaxOn (ridgePosterior (rows A s) z 1 τ) Set.univ (fit A y s lam) ∧
    ∀ v : ℝ≥0, 0 < v → IsMaxOn (ridgePosterior (rows A s) z v τ) Set.univ
      (fit A y s (v * lam)) := by
  intro lam z τ
  have hl : 0 < lam := div_pos (mul_pos (by exact_mod_cast hq) (sub_pos.mpr h2.2.2)) h2.2.1
  have hτ : τ ≠ 0 := inv_ne_zero (Real.toNNReal_pos.mpr hl).ne'
  have hmap (v : ℝ≥0) (hv : 0 < v) : IsMaxOn (ridgePosterior (rows A s) z v τ) Set.univ
      (fit A y s (v * lam)) := by
    simpa only [fit, τ, NNReal.coe_inv, Real.coe_toNNReal _ hl.le, div_inv_eq_mul] using
      isMaxOn_ridgePosterior (rows A s) z hv.ne' hτ
  exact ⟨fun θ _ => ridge_le_ridgeEstimate _ _ hl θ, by simpa using hmap 1 one_pos, hmap⟩

namespace Study

variable (D : Study n c m b r f)

open MathlibExt.Biology.StatisticalGenetics MetaMathlibExt

/-- In the infinitesimal model with independent centered Gaussian effects and errors of
variances `v` and `w`, the aggregate genetic effect is Gaussian with covariance `(m v) K`,
where `K = G Gᵀ / m`. The phenotype has mean `X α` and covariance `(m v) K + w I`. -/
theorem infinitesimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (α : EuclideanSpace ℝ (Fin c)) (β : Ω → EuclideanSpace ℝ (Fin m))
    (ε : Ω → EuclideanSpace ℝ (Fin n)) (hβ : Measurable β) (hε : Measurable ε)
    (hi : IndepFun β ε P) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hβlaw : P.map β = multivariateGaussian 0 (v • 1))
    (hεlaw : P.map ε = multivariateGaussian 0 (w • 1)) :
    let K := Matrix.of (GREML.grm D.G)
    let g := toEuclideanLin D.G ∘ β
    P.map g = multivariateGaussian 0 ((m * v) • K) ∧
    P.map (fun ω => toEuclideanLin D.X α + g ω + ε ω) =
      multivariateGaussian (toEuclideanLin D.X α) ((m * v) • K + w • 1) := by
  intro K g
  have hK : D.G * (v • (1 : Matrix (Fin m) (Fin m) ℝ)) * D.Gᵀ = (m * v) • K := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast D.markers.ne'
    ext i j
    simp only [K, Matrix.smul_apply, smul_eq_mul, of_apply, GREML.grm, Matrix.mul_apply,
      transpose_apply]
    field_simp
  have hV : (v • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := PosSemidef.one.smul hv
  constructor
  · rw [← Measure.map_map (continuous_toEuclideanLin D.G).measurable hβ, hβlaw,
      map_toEuclideanLin_multivariateGaussian D.G 0 hV, map_zero, hK]
  · have h := MixedModel.map_mixedModel_response β ε hβ hε hi D.X α D.G _ _ hV
      (PosSemidef.one.smul hw) hβlaw hεlaw
    rw [MixedModel.phenCov, hK] at h
    exact h

/-- The projection annihilates covariates, so adding any linear combination of them to the
phenotype does not change the adjusted response. -/
theorem project (α : Fin c → ℝ) :
    residualMatrix D.X * D.X = 0 ∧
    rescale (residualMatrix D.X *ᵥ (D.X *ᵥ α + D.y)) = rescale (residualMatrix D.X *ᵥ D.y) :=
  ⟨residualMatrix_mul D.fullRank, congrArg rescale (residualMatrix_mulVec_add D.fullRank α D.y)⟩

/-- Training rows when fold `k` is held out. -/
def training (k : Fin f) := univ.filter fun i => D.fold i ≠ k

/-- The projected and rescaled quantitative trait. -/
def response := rescale (residualMatrix D.X *ᵥ D.y)

/-- The projected and rescaled genotype matrix restricted to one block. -/
def design (a : Fin b) : Matrix (Fin n) {j // D.block j = a} ℝ :=
  fun i j => rescale (residualMatrix D.X *ᵥ D.G.col j.val) i

/-- Level-zero prediction for individual `i` from the block and grid point `j`. Use `univ` for
full-data predictors and `training (fold i)` for predictions supplied to the stack. -/
def blockPrediction (s : Finset (Fin n)) (i : Fin n) (j : Fin b × Fin r) : ℝ :=
  (D.design j.1 i) ⬝ᵥ fit (D.design j.1) D.response s (penalty m (D.grid j.2))

/-- The `n × (b r)` matrix of out-of-fold predictions with columns rescaled to unit variance. -/
def stack : Matrix (Fin n) (Fin b × Fin r) ℝ :=
  fun i j => rescale (fun u => D.blockPrediction (D.training (D.fold u)) u j) i

/-- Level-one coefficients for the complement of fold `k`. -/
def weights (h2 : Set.Ioo (0 : ℝ) 1) (k : Fin f) :=
  fit D.stack D.response (D.training k) (penalty (b * r) h2)

/-- Stack predictions from fold-specific coefficients. -/
def predict (η : Fin f → Fin b × Fin r → ℝ) (i : Fin n) :=
  D.stack i ⬝ᵥ η (D.fold i)

/-- Cross-validation mean squared error on the held-out rows. -/
def loss (h2 : Set.Ioo (0 : ℝ) 1) :=
  (∑ i, (D.response i - D.predict (D.weights h2) i) ^ 2) / n

/-- Approximate leave-one-chromosome-out (LOCO) prediction. Zero the fitted coefficients for
blocks on chromosome `chr` in the fold used for each individual. No regression is refitted. -/
def loco (η : Fin f → Fin b × Fin r → ℝ) (chr : ℕ) :=
  D.predict fun k j => if D.chromosome j.1 = chr then 0 else η k j

/-- The rows used for fitting at either level are exactly the rows outside fold `k`. -/
theorem training_indices (k : Fin f) :
    Set.range ((D.training k).orderEmbOfFin rfl) = {i | D.fold i ≠ k} := by
  rw [Finset.range_orderEmbOfFin]
  ext i
  simp [training]

/-- For any nonempty finite second-level grid there is a minimizer of the sum of held-out
squared errors divided by `n`. At that grid point each fold's coefficients minimize the ridge
objective on its own training complement, and the error uses those coefficients only on the
held-out fold.

Source: Joelle S. Mbatchou, Leland Barnard and Joshua Backman, *Computationally efficient
whole-genome regression for quantitative and binary traits*, Nature Genetics (2021),
<https://doi.org/10.1038/s41588-021-00870-7>. bioRxiv 10.1101/2020.06.19.162354.
Methods, Eqs. (1)–(7); Supplementary Methods, Eqs. (11)–(25) and (27)–(34)
(not read; unverified). -/
theorem select {s : ℕ} (grid : Fin (s + 1) → Set.Ioo (0 : ℝ) 1) :
    ∃ j, (∀ l, D.loss (grid j) ≤ D.loss (grid l)) ∧
      (∀ k, IsMinOn (ridge (rows D.stack (D.training k))
        (D.response ∘ (D.training k).orderEmbOfFin rfl) (penalty (b * r) (grid j)))
        Set.univ (D.weights (grid j) k)) ∧
      D.loss (grid j) = (∑ k, ∑ i ∈ univ.filter (fun i => D.fold i = k),
        (D.response i - D.stack i ⬝ᵥ D.weights (grid j) k) ^ 2) / n := by
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => D.loss (grid j)
  refine ⟨j, hj, ?_, ?_⟩
  · intro k
    have hb : 0 < b := (D.block ⟨0, D.markers⟩).pos
    have hr : 0 < r := lt_of_lt_of_le (by decide) D.gridSize
    exact (fit_spec D.stack D.response (D.training k) (Nat.mul_pos hb hr) (grid j)).1
  rw [loss, ← sum_fiberwise univ D.fold]
  refine congrArg (· / (n : ℝ)) (sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_)
  rw [predict, (mem_filter.mp hi).2]

/-- Masking removes precisely the contribution of the tested chromosome to the held-out
prediction. The coefficients for other blocks remain those of the original fit. -/
theorem loco_eq (η : Fin f → Fin b × Fin r → ℝ) (chr : ℕ) (i : Fin n) :
    D.loco η chr i = ∑ j ∈ univ.filter (fun j : Fin b × Fin r => D.chromosome j.1 ≠ chr),
      D.stack i j * η (D.fold i) j := by
  rw [loco, predict, dotProduct, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : D.chromosome j.1 = chr <;> simp [h]

/-- The residual after subtracting fold-specific LOCO predictions at the selected second-level
heritability. -/
def residual (h2 : Set.Ioo (0 : ℝ) 1) (chr : ℕ) := D.response - D.loco (D.weights h2) chr

open MendelianRandomization in
/-- The single-variant least-squares fit through the origin after subtracting LOCO predictions.
This is `ivw_le_weightedSSR` with unit standard errors. When the projected variant is zero,
the chosen coefficient is zero and every fit ties. -/
theorem variant_fit (h2 : Set.Ioo (0 : ℝ) 1) (chr : ℕ) (g : Fin n → ℝ) :
    let x := residualMatrix D.X *ᵥ g
    let e := D.residual h2 chr
    let A : Matrix (Fin n) (Fin 1) ℝ := fun i _ => x i
    IsMinOn (rss A e) Set.univ (fun _ => (x ⬝ᵥ e) / (x ⬝ᵥ x)) := by
  intro x e A θ _
  change rss A e (fun _ => (x ⬝ᵥ e) / (x ⬝ᵥ x)) ≤ rss A e θ
  rw [rss_eq_sum, rss_eq_sum]
  simpa [weightedSSR, ivw, ivwWeight, A, Matrix.mulVec, dotProduct, sq, mul_comm] using
    ivw_le_weightedSSR x e (fun _ => 1) (θ 0)

/-- Linear score for a variant `g` on chromosome `chr`. Only the variant is projected here:
the phenotype has already been projected and rescaled. The residual variance uses `n - c`
degrees of freedom. A zero denominator gives zero by convention. -/
def linearScore (h2 : Set.Ioo (0 : ℝ) 1) (chr : ℕ) (g : Fin n → ℝ) :=
  let x := residualMatrix D.X *ᵥ g
  let e := D.residual h2 chr
  (x ⬝ᵥ e) / (Real.sqrt ((e ⬝ᵥ e) / (n - c : ℝ)) * Real.sqrt (x ⬝ᵥ x))

/-- Two-sided normal reference probability for the linear score, treating the stacked
prediction as fixed. This is not a claim of exact normality. -/
def normalComparison (h2 : Set.Ioo (0 : ℝ) 1) (chr : ℕ) (g : Fin n → ℝ) :=
  (gaussianReal 0 1).real {z | |D.linearScore h2 chr g| ≤ |z|}

/-- Squaring the linear score gives the identity-covariance statistic divided by the residual
variance. Including the marker in the covariance with weight `a ≥ 0` divides this scaled
statistic by `1 + a ‖x‖²`, where `x` is the projected variant. The prediction is held fixed. -/
theorem linearScore_sq (h2 : Set.Ioo (0 : ℝ) 1) (chr : ℕ) (g : Fin n → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    let x := residualMatrix D.X *ᵥ g
    let e := D.residual h2 chr
    let v := (e ⬝ᵥ e) / (n - c : ℝ)
    D.linearScore h2 chr g ^ 2 = mmChiSq 1 x e / v ∧
      mmChiSq (1 + a • vecMulVec x x) x e / v =
        D.linearScore h2 chr g ^ 2 / (1 + a * (x ⬝ᵥ x)) := by
  intro x e v
  have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  have he : 0 ≤ e ⬝ᵥ e := by simpa using dotProduct_star_self_nonneg e
  have hv : 0 ≤ v := div_nonneg he (sub_nonneg.mpr (by exact_mod_cast D.df.le))
  have hs : D.linearScore h2 chr g ^ 2 = mmChiSq 1 x e / v := by
    change ((x ⬝ᵥ e) / (Real.sqrt v * Real.sqrt (x ⬝ᵥ x))) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hx, mmChiSq, inv_one, one_mulVec,
      one_mulVec, div_div, mul_comm v]
  refine ⟨hs, ?_⟩
  rw [mmChiSq_add_smul_vecMulVec PosDef.one ha, inv_one, one_mulVec, hs, div_right_comm]

/-- For a binary trait, each fold's level-one fit maximizes the logistic log-likelihood on
the other folds minus half the ridge penalty times the squared coefficient norm. -/
def IsLogisticStack (h2 : Set.Ioo (0 : ℝ) 1) (η : Fin f → Fin b × Fin r → ℝ) : Prop :=
  (∀ i, D.y i = 0 ∨ D.y i = 1) ∧ ∀ k,
    let s := D.training k
    let y := D.y ∘ s.orderEmbOfFin rfl
    IsMaxOn (fun u => logisticLogLik (rows D.stack s) 0 y u -
      penalty (b * r) h2 / 2 * (u ⬝ᵥ u)) Set.univ (η k)

/-- For a binary phenotype the score for the variant column `g` at zero coefficient is
`gᵀ (y - sigmoid(o))`, with the fixed null covariate predictor `u` and the masked level-one
prediction added to give the offset `o`. The identity holds for any supplied fold weights,
in particular a logistic ridge fit. -/
theorem logisticScore (η : Fin f → Fin b × Fin r → ℝ) (chr : ℕ) (g u : Fin n → ℝ) :
    let A : Matrix (Fin n) (Fin 1) ℝ := fun i _ => g i
    let o := u + D.loco η chr
    HasFDerivAt (logisticLogLik A o D.y) (Real.dotL fun _ => g ⬝ᵥ (D.y - Real.sigmoid ∘ o)) 0 := by
  intro A o
  have h := hasFDerivAt_logisticLogLik A o D.y 0
  rw [glmPredictor, Matrix.mulVec_zero, zero_add] at h
  exact h

end Study

end Domains.Biology.StatisticalGenetics.Regenie
