/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MixedModelEquations
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
import Domains.Biology.StatisticalGenetics.MixedModel
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# One EM-Bayesian LASSO step

Independent Gaussian locus effects form a single mixed model with block-diagonal prior
covariance. Projecting its conditional law onto one block gives the second moment needed
for that locus's variance update, without assuming a unique maximizer for the hyperprior.

## References

* [C. L. Tamba, Y.-L. Ni and Y.-M. Zhang, *Iterative sure independence screening EM-Bayesian
  LASSO algorithm for multi-locus genome-wide association studies* (Methods, equations
  (5)–(7))][tamba2017isis].
* [S. Xu, *An expectation-maximization algorithm for the Lasso estimation of quantitative
  trait locus effects*][xu2010emlasso].
-/

namespace WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open scoped BigOperators

@[expose] public section

/-- `locusMean X Z β V t y = t Zᵀ V⁻¹ (y − X β)`. When `V` is the observation covariance
`∑ₖ tₖ Zₖ Zₖᵀ + s I`, it is the conditional mean given `Y = y` of a locus effect with incidence
matrix `Z` and prior `N(0, t I)`. -/
noncomputable def locusMean {n q d : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin q))
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  toEuclideanLin (t • (Zᵀ * V⁻¹)) (y - toEuclideanLin X β)

/-- `locusCovariance Z V t = t I − t² Zᵀ V⁻¹ Z`. When `V` is the observation covariance, it is
the conditional covariance given `Y` of a locus effect with incidence matrix `Z` and prior
`N(0, t I)`. -/
noncomputable def locusCovariance {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  t • 1 - t ^ 2 • (Zᵀ * V⁻¹ * Z)

/-- `squaredEffect a C = ∑ᵢ aᵢ² + tr C`, the second moment `E(γᵀγ)` of a random vector `γ` with
mean `a` and covariance `C`. -/
def squaredEffect {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i, (a i) ^ 2) + C.trace

/-- The residual-variance update `σ̂² = (1/n) (y − Xβ)ᵀ [(y − Xβ) − ∑ₖ Zₖ aₖ]` of the
EM-Bayesian LASSO algorithm, for observations `y`, fixed effects `β` and locus effect
estimates `aₖ`. -/
noncomputable def residualVariance {n q p : ℕ} {m : Fin p → ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (β : EuclideanSpace ℝ (Fin q))
    (a : (k : Fin p) → EuclideanSpace ℝ (Fin (m k)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (n : ℝ)) *
    ((y - toEuclideanLin X β).ofLp ⬝ᵥ
      (y - toEuclideanLin X β - ∑ k, toEuclideanLin (Z k) (a k)).ofLp)

/-- `−(d/2) log v − (∑ᵢ gᵢ²)/(2v) + logPrior v`: the complete-data log-posterior of the
variance `v` of a `d`-dimensional locus effect `g` with prior `N(0, v I)` and log hyperprior
density `logPrior`, up to a constant independent of `v`. -/
noncomputable def locusLogPosterior {d : ℕ} (logPrior : ℝ → ℝ) (v : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(d : ℝ) / 2 * Real.log v - (∑ i, (g i) ^ 2) / (2 * v) + logPrior v

/-- The maximizers `v > 0` on `(0, ∞)` of `w ↦ −(d/2) log w − S/(2w) + logPrior w`: the M-step
for the variance of a `d`-dimensional locus effect with second moment `S` and log hyperprior
density `logPrior`. The set may be empty or have several elements. -/
noncomputable def varianceMaximizers (d : ℕ) (logPrior : ℝ → ℝ) (S : ℝ) : Set ℝ :=
  {v | 0 < v ∧ IsMaxOn
    (fun w => -(d : ℝ) / 2 * Real.log w - S / (2 * w) + logPrior w) (Set.Ioi 0) v}

/-- One plug-in EM update at residual variance `s` and locus variances `tₖ`. With
`V = ∑ₖ tₖ Zₖ Zₖᵀ + s I`, it returns the GLS fixed effects `b = (Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹ y`, the
residual variance `(1/n) (y − Xb)ᵀ [(y − Xb) − ∑ₖ Zₖ aₖ]` with `aₖ = tₖ Zₖᵀ V⁻¹ (y − Xb)`, and
for each locus the M-step maximizers for the second moment `∑ᵢ aₖᵢ² + tr Cₖ` with
`Cₖ = tₖ I − tₖ² Zₖᵀ V⁻¹ Zₖ`. -/
noncomputable def emUpdate {n q p : ℕ} {m : Fin p → ℕ}
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (s : ℝ) (t : Fin p → ℝ) (logPrior : Fin p → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin q) × ℝ × ((k : Fin p) → Set ℝ) :=
  let V := phenCov (Matrix.of fun i (j : Σ k, Fin (m k)) => Z j.1 i j.2)
    (Matrix.blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ)) (s • 1)
  let b := toEuclideanLin (glsMatrix X V) y
  let a := fun k => locusMean X (Z k) b V (t k) y
  let C := fun k => locusCovariance (Z k) V (t k)
  (b, residualVariance X Z b a y,
    (fun k => varianceMaximizers (m k) (logPrior k) (squaredEffect (a k) (C k))))

end

open MetaMathlibExt

variable {n p : ℕ} {m : Fin p → ℕ}

-- Stack the effects in the same order as the columns of the incidence matrix.
private abbrev Coord (m : Fin p → ℕ) := Σ k, Fin (m k)

private def stack (g : (k : Fin p) → EuclideanSpace ℝ (Fin (m k))) : EuclideanSpace ℝ (Coord m) :=
  WithLp.toLp 2 fun j => g j.1 j.2

private def design (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ) : Matrix (Fin n) (Coord m) ℝ :=
  Matrix.of fun i j => Z j.1 i j.2

private def prior (m : Fin p → ℕ) (t : Fin p → ℝ) : Matrix (Coord m) (Coord m) ℝ :=
  blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ)

private lemma prior_diagonal (t : Fin p → ℝ) : prior m t = diagonal (fun j => t j.1) := by
  simp only [prior, smul_one_eq_diagonal, blockDiagonal'_diagonal]

-- The rows of this matrix select just the coordinates belonging to k.
private def pick (m : Fin p → ℕ) (k : Fin p) : Matrix (Fin (m k)) (Coord m) ℝ :=
  Matrix.of fun i j => if (⟨k, i⟩ : Coord m) = j then 1 else 0

private lemma pick_entry (k : Fin p) (i : Fin (m k)) (j : Coord m) :
    pick m k i j = if (⟨k, i⟩ : Coord m) = j then 1 else 0 := by
  rfl

private lemma pick_mul {ι : Type*} (k : Fin p) (A : Matrix (Coord m) ι ℝ) (i j) :
    (pick m k * A) i j = A ⟨k, i⟩ j := by
  simp [Matrix.mul_apply, pick_entry, ite_mul]

private lemma mul_pick_transpose {ι : Type*} (k : Fin p) (A : Matrix ι (Coord m) ℝ) (i j) :
    (A * (pick m k)ᵀ) i j = A i ⟨k, j⟩ := by
  simp [Matrix.mul_apply, transpose_apply, pick_entry, mul_ite]

private lemma pick_prior (k : Fin p) (t : Fin p → ℝ) :
    pick m k * prior m t * (pick m k)ᵀ = t k • 1 := by
  ext i j
  simp only [mul_pick_transpose, pick_mul, prior, blockDiagonal'_apply_eq]

private lemma pick_gain (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (t : Fin p → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (k : Fin p) :
    pick m k * (prior m t * (design Z)ᵀ * V⁻¹) = t k • ((Z k)ᵀ * V⁻¹) := by
  have h : pick m k * (prior m t * (design Z)ᵀ) = t k • (Z k)ᵀ := by
    ext i j
    simp [pick_mul, prior_diagonal, diagonal_mul, design]
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul]

private lemma pick_covariance (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (t : Fin p → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (k : Fin p) :
    pick m k * (prior m t - prior m t * (design Z)ᵀ * V⁻¹ * (design Z * prior m t)) *
      (pick m k)ᵀ = locusCovariance (Z k) V (t k) := by
  have h : design Z * prior m t * (pick m k)ᵀ = t k • Z k := by
    ext i j
    simp [mul_pick_transpose, prior_diagonal, mul_diagonal, design, mul_comm]
  rw [Matrix.mul_sub, Matrix.sub_mul, pick_prior, ← Matrix.mul_assoc (pick m k),
    pick_gain, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  rfl

private lemma pick_apply (k : Fin p) (u : EuclideanSpace ℝ (Coord m)) (i : Fin (m k)) :
    toEuclideanLin (pick m k) u i = u ⟨k, i⟩ := by
  simp [Matrix.toLpLin_apply, mulVec, dotProduct, pick_entry, ite_mul]

private lemma design_stack (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (g : (k : Fin p) → EuclideanSpace ℝ (Fin (m k))) :
    toEuclideanLin (design Z) (stack g) = ∑ k, toEuclideanLin (Z k) (g k) := by
  ext i
  simp [design, stack, Matrix.toLpLin_apply, mulVec, dotProduct, Fintype.sum_sigma]

private lemma measurable_stack : Measurable (stack (m := m)) := by
  unfold stack
  fun_prop

-- Under the candidate stacked law, different blocks are independent: all their
-- cross-covariances vanish, and the complete array of coordinates is jointly Gaussian.
private lemma indep_blocks (t : Fin p → ℝ) (hD : (prior m t).PosSemidef) :
    iIndepFun (fun k => toEuclideanLin (pick m k)) (multivariateGaussian 0 (prior m t)) := by
  let μ := multivariateGaussian 0 (prior m t)
  let L : EuclideanSpace ℝ (Coord m) →L[ℝ] ((k : Fin p) → Fin (m k) → ℝ) :=
    .pi fun k => .pi fun i => EuclideanSpace.proj (⟨k, i⟩ : Coord m)
  have hg : HasGaussianLaw (fun (u : EuclideanSpace ℝ (Coord m)) k (i : Fin (m k)) => u ⟨k, i⟩) μ :=
    IsGaussian.hasGaussianLaw_id.map L
  have hi := hg.iIndepFun_of_covariance_eval (fun k l hkl i j => by
    rw [covariance_eval_multivariateGaussian hD]
    exact blockDiagonal'_apply_ne _ _ _ hkl)
  have he (k : Fin p) : (fun u : EuclideanSpace ℝ (Coord m) =>
      WithLp.toLp 2 (fun i : Fin (m k) => u ⟨k, i⟩)) = toEuclideanLin (pick m k) := by
    funext u
    ext i
    exact (pick_apply k u i).symm
  simpa only [Function.comp_def, he] using
    hi.comp (fun _ => WithLp.toLp 2) (fun _ => by fun_prop)

private lemma map_stack {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : (k : Fin p) → Ω → EuclideanSpace ℝ (Fin (m k))) (hγ : ∀ k, Measurable (γ k))
    (hi : iIndepFun γ P) (t : Fin p → ℝ) (hD : (prior m t).PosSemidef)
    (hl : ∀ k, P.map (γ k) = multivariateGaussian 0 (t k • 1)) :
    P.map (fun ω => stack (fun k => γ k ω)) = multivariateGaussian 0 (prior m t) := by
  let μ := multivariateGaussian 0 (prior m t)
  let B := fun (u : EuclideanSpace ℝ (Coord m)) k => toEuclideanLin (pick m k) u
  have hB : Measurable B := Measurable.of_eval fun k => (continuous_toEuclideanLin _).measurable
  have hb (k : Fin p) : μ.map (toEuclideanLin (pick m k)) = P.map (γ k) := by
    rw [hl, map_toEuclideanLin_multivariateGaussian _ _ hD, map_zero, pick_prior]
  have hblocks : P.map (fun ω k => γ k ω) = μ.map B := by
    rw [hi.map_fun_eq_pi_map (fun k => (hγ k).aemeasurable),
      (indep_blocks t hD).map_fun_eq_pi_map (fun k => (continuous_toEuclideanLin _).aemeasurable)]
    exact congrArg Measure.pi (funext fun k => (hb k).symm)
  have hinv : stack ∘ B = id := by
    funext u
    ext ⟨k, i⟩
    exact pick_apply k u i
  calc
    _ = (P.map (fun ω k => γ k ω)).map stack :=
      (Measure.map_map measurable_stack (Measurable.of_eval hγ)).symm
    _ = μ := by rw [hblocks, Measure.map_map measurable_stack hB, hinv, Measure.map_id]

-- The GLS normal equation makes the fitted residual orthogonal, in the precision
-- inner product, to every displacement of the fitted response.
private lemma gls_min {q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hX : IsUnit (Xᵀ * V⁻¹ * X).det) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun b => (y - toEuclideanLin X b).ofLp ⬝ᵥ V⁻¹ *ᵥ (y - toEuclideanLin X b).ofLp)
      Set.univ (toEuclideanLin (glsMatrix X V) y) := by
  let b := glsMatrix X V *ᵥ y.ofLp
  let r := y.ofLp - X *ᵥ b
  have hsol : (Xᵀ * V⁻¹ * X) * glsMatrix X V = Xᵀ * V⁻¹ := by
    rw [glsMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX,
      Matrix.one_mul]
  have hnormal : Xᵀ *ᵥ (V⁻¹ *ᵥ r) = 0 := by
    simp only [r, b, mulVec_sub, mulVec_mulVec, sub_eq_zero, ← Matrix.mul_assoc, hsol]
  apply isMinOn_iff.mpr
  intro z _
  let d := X *ᵥ (b - z.ofLp)
  have hdiff : y.ofLp - X *ᵥ z.ofLp = r + d := by dsimp [r, d]; rw [mulVec_sub]; abel
  have hc : d ⬝ᵥ V⁻¹ *ᵥ r = 0 := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hnormal, dotProduct_zero]
  have hsym : (V⁻¹)ᵀ = V⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.inv.isHermitian.eq
  have hc' : r ⬝ᵥ V⁻¹ *ᵥ d = 0 := by
    rw [← dotProduct_transpose_mulVec, hsym, hc]
  change r ⬝ᵥ V⁻¹ *ᵥ r ≤ (y.ofLp - X *ᵥ z.ofLp) ⬝ᵥ V⁻¹ *ᵥ (y.ofLp - X *ᵥ z.ofLp)
  rw [hdiff, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc, hc']
  have hd : 0 ≤ d ⬝ᵥ V⁻¹ *ᵥ d := by simpa using hV.inv.posSemidef.dotProduct_mulVec_nonneg d
  linarith

private lemma gaussian_second {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) :
    let μ := multivariateGaussian a C
    Integrable (fun g => ∑ i, (g i) ^ 2) μ ∧ (∫ g, ∑ i, (g i) ^ 2 ∂μ) = squaredEffect a C := by
  let μ := multivariateGaussian a C
  have h₂ (i : Fin d) : MemLp (fun g : EuclideanSpace ℝ (Fin d) => g i) 2 μ :=
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp'
      IsGaussian.memLp_two_id
  have hs (i : Fin d) : (∫ g, (g i) ^ 2 ∂μ) = (a i) ^ 2 + C i i := by
    have hv := variance_eq_sub (h₂ i)
    have he : (∫ g, g i ∂μ) = a i := by
      rw [← EuclideanSpace.coe_proj,
        ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
      simp [μ]
    rw [variance_eval_multivariateGaussian hC, he] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  refine ⟨integrable_finsetSum _ (fun i _ => (h₂ i).integrable_sq), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h₂ i).integrable_sq)]
  simp only [hs, Finset.sum_add_distrib, squaredEffect, Matrix.trace, Matrix.diag]

private lemma expected_objective {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (logPrior : ℝ → ℝ) (v : ℝ)
    (h : Integrable (fun g => ∑ i, (g i) ^ 2) μ) :
    (∫ g, locusLogPosterior logPrior v g ∂μ) = -(d : ℝ) / 2 * Real.log v -
      (∫ g, ∑ i, (g i) ^ 2 ∂μ) / (2 * v) + logPrior v := by
  unfold locusLogPosterior
  have hsub : Integrable (fun g => -(d : ℝ) / 2 * Real.log v - (∑ i, (g i) ^ 2) / (2 * v)) μ :=
    (integrable_const _).sub (h.div_const _)
  rw [integral_add hsub (integrable_const _),
    integral_sub (integrable_const _) (h.div_const (2 * v)), integral_div]
  simp

-- Restrict the joint Gaussian posterior to one block. The same projection proves that
-- the stated covariance is positive semidefinite, including when it is singular.
private lemma project_posterior {q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ) (β : EuclideanSpace ℝ (Fin q))
    (t : Fin p → ℝ) (s : ℝ) (hD : (prior m t).PosSemidef)
    (hR : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) (k : Fin p) (y : EuclideanSpace ℝ (Fin n)) :
    let A := design Z
    let D := prior m t
    let V := phenCov A D (s • 1)
    let K := D * Aᵀ * V⁻¹
    let S := D - K * (A * D)
    (locusCovariance (Z k) V (t k)).PosSemidef ∧
      (multivariateGaussian (toEuclideanLin K (y - toEuclideanLin X β)) S).map
        (toEuclideanLin (pick m k)) =
        multivariateGaussian (locusMean X (Z k) β V (t k) y) (locusCovariance (Z k) V (t k)) := by
  intro A D V K S
  have hS : S.PosSemidef := posSemidef_sub_mul_inv_mul hD hR A
  have hC := pick_covariance Z t V k
  change pick m k * S * (pick m k)ᵀ = _ at hC
  constructor
  · rw [← hC, ← conjTranspose_eq_transpose_of_trivial]
    exact hS.mul_mul_conjTranspose_same _
  · rw [map_toEuclideanLin_multivariateGaussian _ _ hS, hC]
    congr 1
    change (toLpLin 2 2 (pick m k) ∘ₗ toLpLin 2 2 K) _ = _
    rw [← toLpLin_mul_same, pick_gain]
    rfl

/-- **One EM-Bayesian LASSO step for the multi-locus mixed model.** Conditional on the
current variance components, mutually independent Gaussian locus effects and independent
Gaussian noise give observation covariance `V`, the GLS fixed-effect estimate, and the
Gaussian posterior locus means, covariances and squared-effect moments. Each locus-variance
M-step maximizes the expected complete-data log-posterior, which depends on the posterior only
through its second moment.

Each `logPrior k` is the log of a hyperprior density on positive variances; it need not be
normalizable (for example Jeffreys' `-Real.log v`). This leaves its lasso-inducing choice
explicit rather than asserting a universal closed-form update. `varianceMaximizers` specifies
the M-step whenever such a positive maximizer is chosen. Finite positive observation and locus
dimensions, positive current variances, and a nonsingular GLS normal matrix are the regularity
conditions for these formulas. Conditional-law and moment identities hold almost everywhere in
the observation law. They use a fixed current `β`; `emUpdate` records the algorithm's plug-in
use of the GLS estimate in these formulas.

`V` is `phenCov Z' G (s • 1)` for the incidence matrices `Zₖ` side by side as `Z'` and the
block-diagonal `G = diag(tₖ I)`, and the fixed effects are `glsMatrix X V`. For this stacked
model the marginal law is
`MathlibExt.Biology.StatisticalGenetics.MixedModel.map_mixedModel_response`, and the
conditional law of `γₖ` is the `k`-th block of
`MathlibExt.Biology.StatisticalGenetics.MixedModel.condDistrib_mixedModel`; Gaussian conditioning
is `MetaMathlibExt.condDistrib_multivariateGaussian`.

Sources: C. L. Tamba, Y. L. Ni and Y. M. Zhang, "Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies", PLoS
Computational Biology (2017), Methods, "EM-Bayesian LASSO (EM-BLASSO)", equations (5)–(7),
https://doi.org/10.1371/journal.pcbi.1005357; S. Xu, "An expectation-maximization algorithm
for the Lasso estimation of quantitative trait locus effects", Heredity 105 (2010),
483–494, https://doi.org/10.1038/hdy.2009.180. -/
public theorem em_step {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n q p : ℕ) (m : Fin p → ℕ)
    (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : (k : Fin p) → Matrix (Fin n) (Fin (m k)) ℝ)
    (β : EuclideanSpace ℝ (Fin q)) (s : ℝ) (t : Fin p → ℝ)
    (γ : (k : Fin p) → Ω → EuclideanSpace ℝ (Fin (m k)))
    (ε : Ω → EuclideanSpace ℝ (Fin n))
    (logPrior : Fin p → ℝ → ℝ)
    (hn : 0 < n) (hm : ∀ k, 0 < m k) (hs : 0 < s) (ht : ∀ k, 0 < t k)
    (hγ : ∀ k, Measurable (γ k)) (hε : Measurable ε)
    (hγind : iIndepFun γ P)
    (hnoise : IndepFun (fun ω => fun k => γ k ω) ε P)
    (hγlaw : ∀ k, P.map (γ k) = multivariateGaussian 0 (t k • 1))
    (hεlaw : P.map ε = multivariateGaussian 0 (s • 1))
    (hX : IsUnit (Xᵀ * (phenCov (Matrix.of fun i (j : Σ k, Fin (m k)) => Z j.1 i j.2)
      (Matrix.blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ))
      (s • 1))⁻¹ * X).det) :
    let V := phenCov (Matrix.of fun i (j : Σ k, Fin (m k)) => Z j.1 i j.2)
      (Matrix.blockDiagonal' fun k => t k • (1 : Matrix (Fin (m k)) (Fin (m k)) ℝ)) (s • 1)
    let Y : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => toEuclideanLin X β + (∑ k, toEuclideanLin (Z k) (γ k ω)) + ε ω
    let a := fun k y => locusMean X (Z k) β V (t k) y
    let C := fun k => locusCovariance (Z k) V (t k)
    P.map Y = multivariateGaussian (toEuclideanLin X β) V ∧
      (∀ y, IsMinOn
        (fun b => (y - toEuclideanLin X b).ofLp ⬝ᵥ
          V⁻¹ *ᵥ (y - toEuclideanLin X b).ofLp)
        Set.univ (toEuclideanLin (glsMatrix X V) y)) ∧
      (∀ᵐ y ∂P.map Y,
        ∀ k,
          let ν := condDistrib (γ k) Y P y
          ν = multivariateGaussian (a k y) (C k) ∧
            (∫ g, g ∂ν) = a k y ∧
            (∀ i j, covariance (fun g => g i) (fun g => g j) ν = C k i j) ∧
            (∫ g, ∑ i, (g i) ^ 2 ∂ν) = squaredEffect (a k y) (C k) ∧
            (∀ v, 0 < v →
              (∫ g, locusLogPosterior (logPrior k) v g ∂ν) =
                -(m k : ℝ) / 2 * Real.log v -
                  squaredEffect (a k y) (C k) / (2 * v) + logPrior k v) ∧
            (∀ v, v ∈ varianceMaximizers (m k) (logPrior k)
                (squaredEffect (a k y) (C k)) ↔
              0 < v ∧ IsMaxOn
                (fun w => ∫ g, locusLogPosterior (logPrior k) w g ∂ν)
                (Set.Ioi 0) v)) := by
  intro V Y a C
  let u := fun ω => stack (fun k => γ k ω)
  have hu : Measurable u := measurable_stack.comp (.of_eval hγ)
  have hi : IndepFun u ε P := hnoise.comp measurable_stack measurable_id
  -- Nonempty coordinate sets make positivity of the two diagonal matrices equivalent
  -- to positivity of their scalar variances.
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let (k : Fin p) : Nonempty (Fin (m k)) := ⟨⟨0, hm k⟩⟩
  have hD : (prior m t).PosDef := by
    simpa only [prior_diagonal, posDef_diagonal_iff, Sigma.forall, forall_const] using ht
  have hR : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    simpa only [smul_one_eq_diagonal, posDef_diagonal_iff, forall_const] using hs
  have huLaw := map_stack P γ hγ hγind t hD.posSemidef hγlaw
  have hY : (fun ω => toEuclideanLin X β + toEuclideanLin (design Z) (u ω) + ε ω) = Y := by
    funext ω
    simp only [Y, u, design_stack]
  have hmarg := map_mixedModel_response u ε hu hε hi X β (design Z) (prior m t) (s • 1)
    hD.posSemidef hR.posSemidef huLaw hεlaw
  have hcond := condDistrib_mixedModel hu hε hi hD hR huLaw hεlaw X (design Z) β
  rw [hY] at hmarg hcond
  refine ⟨hmarg, gls_min X (posDef_phenCov (Z := design Z) hD hR) hX, ?_⟩
  have hYm : Measurable Y := hY ▸ (measurable_const.add
    ((continuous_toEuclideanLin (design Z)).measurable.comp hu)).add hε
  rw [ae_all_iff]
  intro k
  have hp := (continuous_toEuclideanLin (pick m k)).measurable
  have hk : (toEuclideanLin (pick m k)) ∘ u = γ k := by
    funext ω
    ext i
    exact pick_apply k (u ω) i
  have hb := condDistrib_comp (μ := P) hYm.aemeasurable hu.aemeasurable hp
  rw [hk] at hb
  filter_upwards [hb, hcond] with y hy hyJoint
  obtain ⟨hC, hproj⟩ := project_posterior X Z β t s hD.posSemidef hR k y
  have hl : condDistrib (γ k) Y P y = multivariateGaussian (a k y) (C k) := by
    rw [hy, Kernel.map_apply _ hp, hyJoint]
    exact hproj
  dsimp only
  rw [hl]
  change (C k).PosSemidef at hC
  obtain ⟨hint, hsquare⟩ := gaussian_second (a k y) hC
  have hobj (v : ℝ) :
      (∫ g, locusLogPosterior (logPrior k) v g ∂multivariateGaussian (a k y) (C k)) =
      -(m k : ℝ) / 2 * Real.log v - squaredEffect (a k y) (C k) / (2 * v) + logPrior k v := by
    rw [expected_objective _ _ hint, hsquare]
  exact ⟨rfl, integral_id_multivariateGaussian, covariance_eval_multivariateGaussian hC,
    hsquare, fun v _ => hobj v, fun v => by simp only [hobj]; rfl⟩

end WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted
