/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ZINBWaVE
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# ZINB-WaVE regression model and penalized likelihood

Euclidean coordinates of the ZINB-WaVE parameters, balanced regularization weights, the joint
loading matrix, weighted SVD re-splitting and local penalized-likelihood estimates.

## Main results

`WantedExt.Biology.ZINBWaVEWanted.model_and_penalized_likelihood` collects the negative-binomial
mass, mean, variance and Poisson limit, the zero-inflated law, the independent cell–gene count law
with its links and intercepts, the penalized objective, local estimates, a nonconcave example and
SVD re-splitting of the shared factors and joint loadings. The re-splitting comes from the
spectral theorem for the Gram matrix of `W α`, whose rank is at most the number of factors `K`;
its optimality among factorizations of the same product follows from the Cauchy–Schwarz
inequality.

Source: D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit and J.-P. Vert,
"A general and flexible method for signal extraction from single-cell RNA-seq data",
Nature Communications 9 (2018), 284, Methods, "ZINB-WaVE model" and "ZINB-WaVE estimation
procedure", Lemma 1, https://doi.org/10.1038/s41467-017-02554-5, PMCID PMC5773593.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.ZINBWaVEWanted

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.Omics.ZINBWaVE
open MathlibExt.Probability.Causality (popVar popMean)
open scoped Matrix NNReal unitInterval Topology

/-- Euclidean coordinates of the model parameters: the product, in this order, of the shared factor
matrix W (n × K), the cell-covariate coefficients β_μ and β_π (M × J each), the gene-covariate
coefficients γ_μ and γ_π (L × n each), the loadings α_μ and α_π (K × J each) and the gene log
inverse dispersions ζ ∈ ℝ^J. -/
abbrev Coordinates (n J M L K : ℕ) :=
  Matrix (Fin n) (Fin K) ℝ ×
  Matrix (Fin M) (Fin J) ℝ × Matrix (Fin M) (Fin J) ℝ ×
  Matrix (Fin L) (Fin n) ℝ × Matrix (Fin L) (Fin n) ℝ ×
  Matrix (Fin K) (Fin J) ℝ × Matrix (Fin K) (Fin J) ℝ × (Fin J → ℝ)

/-- Read the two channels, shared factors and log dispersions from Euclidean coordinates. -/
def parameters {n J M L K : ℕ} (c : Coordinates n J M L K) : Parameters n J M L K :=
  let (W, bm, bp, gm, gp, am, ap, z) := c
  ⟨W, ⟨bm, gm, am⟩, ⟨bp, gp, ap⟩, z⟩

/-- Balanced regularization weights with scale ε ≥ 0 for n cells and J genes: ε/J for the
cell-covariate coefficients β, ε/n for the gene-covariate coefficients γ, ε/n for the shared factor
matrix W, ε/J for the loadings α, and ε for the variance of the gene log inverse dispersions ζ. -/
def balancedWeights (n J : ℕ) (ε : ℝ≥0) : Weights :=
  ⟨ε / J, ε / n, ε / n, ε / J, ε⟩

/-- The two loading blocks concatenated along the gene index. -/
def loadings {n J M L K : ℕ} (P : Parameters n J M L K) :
    Matrix (Fin K) (Bool × Fin J) ℝ :=
  fun k cj => if cj.1 then P.zi.alpha k cj.2 else P.nb.alpha k cj.2

/-- Weighted SVD re-splitting of the shared product with both loading blocks. Zero singular
directions are padded with zero columns; positive singular directions have unit left and right
vectors. Positive factor weights give the reciprocal fourth-root scalings of Lemma 1. -/
def SVDResplit {n J M L K : ℕ} (w : Weights) (P Q : Parameters n J M L K) : Prop :=
  Q.nb.beta = P.nb.beta ∧ Q.zi.beta = P.zi.beta ∧
  Q.nb.gamma = P.nb.gamma ∧ Q.zi.gamma = P.zi.gamma ∧ Q.zeta = P.zeta ∧
  ∃ (U : Matrix (Fin n) (Fin K) ℝ)
    (V : Matrix (Bool × Fin J) (Fin K) ℝ) (s : Fin K → ℝ),
    (∀ k, 0 ≤ s k) ∧ Antitone s ∧
    Uᵀ * U = Matrix.diagonal (fun k => if 0 < s k then 1 else 0) ∧
    Vᵀ * V = Matrix.diagonal (fun k => if 0 < s k then 1 else 0) ∧
    P.W * loadings P = U * Matrix.diagonal s * Vᵀ ∧
    Q.W = ((w.alpha : ℝ) / (w.W : ℝ)) ^ (1 / 4 : ℝ) •
      (U * Matrix.diagonal (fun k => Real.sqrt (s k))) ∧
    loadings Q = ((w.W : ℝ) / (w.alpha : ℝ)) ^ (1 / 4 : ℝ) •
      (Matrix.diagonal (fun k => Real.sqrt (s k)) * Vᵀ)

/-- Local penalized-likelihood estimates with orthogonal shared-factor and joint-loading columns,
expressed in the ordinary finite-dimensional topology. Existence is not asserted for every array. -/
def localEstimates {n J M L K : ℕ} (D : Design n J M L) (w : Weights)
    (y : Fin n × Fin J → ℕ) : Set (Coordinates n J M L K) :=
  {c | IsLocalMax (fun q => (parameters q).penalizedLogLikelihood D w y) c ∧
    ∀ k l : Fin K, k ≠ l →
      (∑ i, (parameters c).W i k * (parameters c).W i l) = 0 ∧
      (∑ cj : Bool × Fin J,
        loadings (parameters c) k cj * loadings (parameters c) l cj) = 0}

/-! ### Negative-binomial and zero-inflated laws -/

private theorem negBinomial_facts (μ θ : ℝ) (hμ : 0 ≤ μ) (hθ : 0 < θ) :
    IsProbabilityMeasure (negBinomialMeasure θ μ) ∧
      (∀ k : ℕ, (negBinomialMeasure θ μ).real {k} =
        Real.Gamma (k + θ) / (Real.Gamma (k + 1) * Real.Gamma θ) *
          (θ / (θ + μ)) ^ θ * (μ / (μ + θ)) ^ k) ∧
      (∫ k : ℕ, (k : ℝ) ∂negBinomialMeasure θ μ) = μ ∧
      variance (fun k : ℕ => (k : ℝ)) (negBinomialMeasure θ μ) = μ + μ ^ 2 / θ := by
  refine ⟨isProbabilityMeasure_negBinomialMeasure hθ hμ, fun k => ?_,
    integral_negBinomialMeasure hθ hμ, ?_⟩
  · rw [negBinomialMeasure_real_singleton_eq_gamma hθ hμ, add_comm (k : ℝ) θ, add_comm μ θ]
  · rw [← zinbMeasure_no_dropout hθ hμ, variance_zinbMeasure 0 hθ hμ]
    simp

private theorem negBinomial_tendsto_poisson (μ : ℝ≥0) (k : ℕ) :
    Tendsto (fun θ : ℝ => (negBinomialMeasure θ μ).real {k}) atTop
      (𝓝 ((poissonMeasure μ).real {k})) := by
  have hQ : ((Polynomial.X + Polynomial.C (μ : ℝ)) ^ k).Monic := (Polynomial.monic_X_add_C _).pow k
  have hA : Tendsto (fun θ : ℝ =>
      (ascPochhammer ℝ k).eval θ / ((Polynomial.X + Polynomial.C (μ : ℝ)) ^ k).eval θ)
      atTop (𝓝 1) := by
    have h := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P := ascPochhammer ℝ k)
      (Q := (Polynomial.X + Polynomial.C (μ : ℝ)) ^ k) (by
        rw [Polynomial.degree_eq_natDegree (monic_ascPochhammer ℝ k).ne_zero,
          Polynomial.degree_eq_natDegree hQ.ne_zero, ascPochhammer_natDegree,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one])
    rwa [(monic_ascPochhammer ℝ k).leadingCoeff, hQ.leadingCoeff, div_one] at h
  have hB : Tendsto (fun θ : ℝ => ((1 + (μ : ℝ) / θ) ^ θ)⁻¹) atTop (𝓝 (Real.exp (-(μ : ℝ)))) := by
    rw [Real.exp_neg]
    exact (Real.tendsto_one_add_div_rpow_exp (μ : ℝ)).inv₀ (Real.exp_pos _).ne'
  have hlim := (hA.mul hB).mul_const ((μ : ℝ) ^ k / (Nat.factorial k : ℝ))
  rw [one_mul] at hlim
  rw [poissonMeasure_real_singleton]
  convert hlim.congr' ?_ using 2
  · ring
  filter_upwards [eventually_gt_atTop 0] with θ hθ
  have hμ : (0 : ℝ) ≤ μ := μ.2
  have hθμ : 0 < θ + μ := by linarith
  rw [negBinomialMeasure_real_singleton hθ hμ, negBinomialReal]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have h1 : θ / (θ + μ) = (1 + (μ : ℝ) / θ)⁻¹ := by
    field_simp
  rw [h1, Real.inv_rpow (by positivity), div_pow]
  field_simp

private theorem zinb_facts (μ θ : ℝ) (p : unitInterval) (hμ : 0 ≤ μ) (hθ : 0 < θ) :
    IsProbabilityMeasure (zinbMeasure p θ μ) ∧
      zinbMeasure p θ μ =
        ((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map
          (fun z : Bool × ℕ => if z.1 then 0 else z.2) ∧
      (∀ k : ℕ, (zinbMeasure p θ μ).real {k} =
        (if k = 0 then (p : ℝ) else 0) + (1 - (p : ℝ)) *
          (negBinomialMeasure θ μ).real {k}) :=
  ⟨isProbabilityMeasure_zinbMeasure p hθ hμ, rfl, fun k => by
    rw [zinbMeasure_real_singleton p hθ hμ, negBinomialMeasure_real_singleton hθ hμ]⟩

section Model

variable {n J M L K : ℕ}

private theorem countLaw_iIndepFun (P : Parameters n J M L K) (D : Design n J M L) :
    iIndepFun (fun ij : Fin n × Fin J => fun z : (Fin n × Fin J → ℕ) => z ij)
      (P.countLaw D) :=
  iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)

private theorem countLaw_hasLaw (P : Parameters n J M L K) (D : Design n J M L)
    (ij : Fin n × Fin J) :
    HasLaw (fun z : (Fin n × Fin J → ℕ) => z ij)
      (zinbMeasure (P.gate D ij.1 ij.2) (P.size ij.2) (P.mean D ij.1 ij.2))
      (P.countLaw D) where
  aemeasurable := (measurable_pi_apply ij).aemeasurable
  map_eq := (measurePreserving_eval (fun ij : Fin n × Fin J => P.cellLaw D ij.1 ij.2) ij).map_eq

private theorem log_sigmoid_ratio (s : ℝ) :
    Real.log (Real.sigmoid s / (1 - Real.sigmoid s)) = s := by
  have h : 1 - Real.sigmoid s = Real.sigmoid s * Real.exp (-s) := by
    rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
  rw [h, div_mul_eq_div_div, div_self (Real.sigmoid_pos s).ne', one_div, ← Real.exp_neg,
    neg_neg, Real.log_exp]

private theorem link_identities (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n)
    (j : Fin J) :
    0 < P.mean D i j ∧ 0 < P.size j ∧
      0 < (P.gate D i j : ℝ) ∧ (P.gate D i j : ℝ) < 1 ∧
      Real.log (P.mean D i j) =
        (D.X * P.nb.beta + (D.V * P.nb.gamma)ᵀ + P.W * P.nb.alpha + D.meanOffset) i j ∧
      Real.log ((P.gate D i j : ℝ) / (1 - (P.gate D i j : ℝ))) =
        (D.X * P.zi.beta + (D.V * P.zi.gamma)ᵀ + P.W * P.zi.alpha + D.gateOffset) i j ∧
      Real.log (P.size j) = P.zeta j := by
  obtain ⟨hm, hg, hg', hs⟩ := P.parameter_bounds D i j
  exact ⟨hm, hs, hg, hg', Real.log_exp _, log_sigmoid_ratio _, Real.log_exp _⟩

private theorem intercept_rows (P : Parameters n J M L K) (D : Design n J M L) :
    (∀ (a : Fin M), D.xIntercept = some a → ∀ i j,
      D.X i a * P.nb.beta a j = P.nb.beta a j ∧
      D.X i a * P.zi.beta a j = P.zi.beta a j) ∧
    (∀ (b : Fin L), D.vIntercept = some b → ∀ i j,
      D.V j b * P.nb.gamma b i = P.nb.gamma b i ∧
      D.V j b * P.zi.gamma b i = P.zi.gamma b i) :=
  ⟨fun a ha i _ => by simp [D.x_ones a ha i], fun b hb _ j => by simp [D.v_ones b hb j]⟩

private theorem logLikelihood_eq_sum_zinb (P : Parameters n J M L K) (D : Design n J M L)
    (y : Fin n × Fin J → ℕ) :
    P.logLikelihood D y =
      ∑ i, ∑ j, Real.log ((zinbMeasure (P.gate D i j) (P.size j)
        (P.mean D i j)).real {y (i, j)}) := by
  rw [Parameters.logLikelihood_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [zinbMeasure_real_singleton _ (P.parameter_bounds D i j).2.2.2
    (P.parameter_bounds D i j).1.le]
  rfl

private theorem penalty_eq_sum (P : Parameters n J M L K) (D : Design n J M L) (w : Weights) :
    P.penalty D w =
      (w.beta : ℝ) / 2 * (rowsSq P.nb.beta D.xIntercept + rowsSq P.zi.beta D.xIntercept) +
      (w.gamma : ℝ) / 2 * (rowsSq P.nb.gamma D.vIntercept + rowsSq P.zi.gamma D.vIntercept) +
      (w.W : ℝ) / 2 * rowsSq P.W none +
      (w.alpha : ℝ) / 2 * (rowsSq P.nb.alpha none + rowsSq P.zi.alpha none) +
      (w.zeta : ℝ) / 2 *
        ((∑ j, (P.zeta j - (∑ t, P.zeta t) / J) ^ 2) / ((J : ℝ) - 1)) := by
  simp only [Parameters.penalty, popVar, popMean, Fintype.card_fin]

private theorem popVar_const_eq_zero (hJ : 0 < J) (c : ℝ) : popVar (fun _ : Fin J => c) = 0 := by
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp [popVar, popMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hJ']

private theorem balancedWeights_coe (ε : ℝ≥0) :
    ((balancedWeights n J ε).beta : ℝ) = (ε : ℝ) / J ∧
    ((balancedWeights n J ε).alpha : ℝ) = (ε : ℝ) / J ∧
    ((balancedWeights n J ε).gamma : ℝ) = (ε : ℝ) / n ∧
    ((balancedWeights n J ε).W : ℝ) = (ε : ℝ) / n ∧
    (balancedWeights n J ε).zeta = ε := by
  simp [balancedWeights, NNReal.coe_div]

private theorem mem_localEstimates_iff (D : Design n J M L) (w : Weights) (y : Fin n × Fin J → ℕ) :
    ∀ c : Coordinates n J M L K, c ∈ localEstimates D w y ↔
      (∃ S ∈ 𝓝 c, ∀ q ∈ S,
        (parameters q).penalizedLogLikelihood D w y ≤
          (parameters c).penalizedLogLikelihood D w y) ∧
      ∀ k l : Fin K, k ≠ l →
        (∑ i, (parameters c).W i k * (parameters c).W i l) = 0 ∧
        (∑ cj : Bool × Fin J,
          loadings (parameters c) k cj * loadings (parameters c) l cj) = 0 := by
  intro c
  simp only [localEstimates, Set.mem_ofPred_eq, IsLocalMax, IsMaxFilter,
    Filter.eventually_iff_exists_mem]

end Model

/-! ### A nonconcave example -/

/-- The design of the nonconcavity example: one cell, two genes, zero covariates and offsets. -/
private def nonconcaveDesign : Design 1 2 1 1 where
  X := 0
  V := 0
  meanOffset := 0
  gateOffset := 0
  xIntercept := none
  vIntercept := none
  x_ones := by simp
  v_ones := by simp

/-- Counts `3` for the first gene and `0` for the second. -/
private def nonconcaveCounts : Fin 1 × Fin 2 → ℕ := fun ij => if ij.2 = 0 then 3 else 0

/-- The point with shared factor `s` and first-gene mean loading `s`, all else zero. -/
private def nonconcavePoint (s : ℝ) : Coordinates 1 2 1 1 1 :=
  (Matrix.of fun _ _ => s, 0, 0, 0, 0, Matrix.of fun _ j => if j = 0 then s else 0, 0, 0)

private theorem negBinomialReal_one_three (μ : ℝ) (hμ : 0 ≤ μ) :
    negBinomialReal 1 μ 3 = μ ^ 3 / (1 + μ) ^ 4 := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  rw [negBinomialReal, ascPochhammer_eval_one, Real.rpow_one]
  field_simp

private theorem negBinomialReal_one_one_zero : negBinomialReal 1 1 0 = 1 / 2 := by
  rw [negBinomialReal_zero, Real.rpow_one]
  norm_num

private theorem objective_nonconcavePoint (ε : ℝ≥0) (s : ℝ) :
    (parameters (nonconcavePoint s)).penalizedLogLikelihood nonconcaveDesign
        (balancedWeights 1 2 ε) nonconcaveCounts =
      Real.log ((1 - 2⁻¹) * (Real.exp (s * s) ^ 3 / (1 + Real.exp (s * s)) ^ 4)) +
        Real.log (2⁻¹ + (1 - 2⁻¹) * (1 / 2)) -
        ((ε : ℝ) / 2 * (s ^ 2) + (ε : ℝ) / 2 / 2 * (s ^ 2)) := by
  rw [Parameters.penalizedLogLikelihood, Parameters.logLikelihood_eq_sum]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two]
  have hg : ∀ j, ((parameters (nonconcavePoint s)).gate nonconcaveDesign 0 j : ℝ) = 2⁻¹ := by
    intro j
    simp [Parameters.gate, Channel.predictor, parameters, nonconcavePoint, nonconcaveDesign,
      unitInterval.sigmoid, Subtype.coind, Real.sigmoid_zero]
  have hz : ∀ j, (parameters (nonconcavePoint s)).size j = 1 := by
    intro j
    simp [Parameters.size, parameters, nonconcavePoint]
  have hm0 : (parameters (nonconcavePoint s)).mean nonconcaveDesign 0 0 = Real.exp (s * s) := by
    simp [Parameters.mean, Channel.predictor, parameters, nonconcavePoint, nonconcaveDesign,
      Matrix.mul_apply, Matrix.of_apply]
  have hm1 : (parameters (nonconcavePoint s)).mean nonconcaveDesign 0 1 = 1 := by
    simp [Parameters.mean, Channel.predictor, parameters, nonconcavePoint, nonconcaveDesign,
      Matrix.mul_apply, Matrix.of_apply]
  simp only [Parameters.atom, hg, hz, hm0, hm1, nonconcaveCounts]
  simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_true, ite_false]
  rw [negBinomialReal_one_three _ (Real.exp_nonneg _), negBinomialReal_one_one_zero]
  simp only [Parameters.penalty, balancedWeights, rowsSq, parameters, nonconcavePoint]
  simp [popVar, popMean, Matrix.of_apply]

private theorem exists_not_concaveOn :
    ∃ (D₀ : Design 1 2 1 1) (y₀ : Fin 1 × Fin 2 → ℕ) (ε₀ : ℝ≥0),
      0 < ε₀ ∧ ¬ ConcaveOn ℝ Set.univ
        (fun c : Coordinates 1 2 1 1 1 =>
          (parameters c).penalizedLogLikelihood D₀ (balancedWeights 1 2 ε₀) y₀) := by
  refine ⟨nonconcaveDesign, nonconcaveCounts, 1 / 10, by norm_num, fun h => ?_⟩
  set t := Real.sqrt (Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htt : t * t = Real.log 2 := Real.mul_self_sqrt hl2.le
  have hmid :
      (1 / 2 : ℝ) • nonconcavePoint t + (1 / 2 : ℝ) • nonconcavePoint (-t) = nonconcavePoint 0 := by
    simp only [nonconcavePoint]
    ext <;> simp [Matrix.of_apply]
    split_ifs <;> ring
  have key := h.2 (Set.mem_univ (nonconcavePoint t)) (Set.mem_univ (nonconcavePoint (-t)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [hmid, smul_eq_mul, objective_nonconcavePoint] at key
  rw [neg_mul_neg, htt, Real.exp_log (by norm_num), mul_zero, Real.exp_zero, neg_sq,
    Real.sq_sqrt hl2.le] at key
  have h2 : (2 : ℝ) * Real.log (128 / 81) > Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have e1 : Real.log ((1 - 2⁻¹) * ((2 : ℝ) ^ 3 / (1 + 2) ^ 4)) =
      Real.log (128 / 81) + Real.log ((1 - 2⁻¹) * ((1 : ℝ) ^ 3 / (1 + 1) ^ 4)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [e1] at key
  push_cast at key
  nlinarith

/-! ### SVD re-splitting -/

section SVD

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Spectral data of the Gram matrix of a real matrix, indexed by `Fin (card κ)` with antitone
eigenvalues. -/
private theorem gram_spectral [DecidableEq κ] (M : Matrix ι κ ℝ) :
    ∃ (Pf : Matrix κ (Fin (Fintype.card κ)) ℝ) (lam : Fin (Fintype.card κ) → ℝ),
      Pfᵀ * Pf = 1 ∧ Pf * Pfᵀ = 1 ∧ (∀ j, 0 ≤ lam j) ∧ Antitone lam ∧
      (M * Pf)ᵀ * (M * Pf) = diagonal lam ∧
      Fintype.card {j // lam j ≠ 0} ≤ M.rank := by
  have hG : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  set hH := hG.isHermitian
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  let Pm : Matrix κ κ ℝ := hH.eigenvectorUnitary
  have hP : Pmᵀ * Pm = 1 := by
    simpa only [Pm, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP' : Pm * Pmᵀ = 1 := by
    simpa only [Pm, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
      Unitary.coe_star] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hd : Pmᵀ * (Mᵀ * M) * Pm = diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] at h
    simpa only [Function.id_comp] using h
  have heig : ∀ i, hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := fun i => rfl
  refine ⟨Pm.submatrix id e, hH.eigenvalues₀, ?_, ?_, ?_, hH.eigenvalues₀_antitone, ?_, ?_⟩
  · ext a b
    have := congrFun (congrFun hP (e a)) (e b)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using this
  · ext a b
    have := congrFun (congrFun hP' a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [← this]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl))
  · intro j
    have := hG.eigenvalues_nonneg (e j)
    rwa [heig, Equiv.symm_apply_apply] at this
  · ext a b
    have := congrFun (congrFun hd (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id,
      Matrix.diagonal_apply, e.injective.eq_iff, heig, Equiv.symm_apply_apply] at this ⊢
    rw [← this]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  · have hr := hH.rank_eq_card_non_zero_eigs
    have h1 : (Mᵀ * M).rank ≤ M.rank := rank_mul_le_right _ _
    have h2 : Fintype.card {j // hH.eigenvalues₀ j ≠ 0} =
        Fintype.card {i // hH.eigenvalues i ≠ 0} :=
      Fintype.card_congr (e.subtypeEquiv (fun j => by rw [heig, Equiv.symm_apply_apply]))
    omega

private theorem exists_svd_of_data (M : Matrix ι κ ℝ) (K N : ℕ) (A : Matrix ι (Fin N) ℝ)
    (Pf : Matrix κ (Fin N) ℝ) (lam : Fin N → ℝ) (hP : Pfᵀ * Pf = 1) (hl0 : ∀ j, 0 ≤ lam j)
    (hanti : Antitone lam) (hA : Aᵀ * A = diagonal lam) (hM : M = A * Pfᵀ)
    (hpos : ∀ j : Fin N, 0 < lam j → j.val < K) :
    ∃ (U : Matrix ι (Fin K) ℝ) (V : Matrix κ (Fin K) ℝ) (s : Fin K → ℝ),
      (∀ k, 0 ≤ s k) ∧ Antitone s ∧
      Uᵀ * U = diagonal (fun k => if 0 < s k then 1 else 0) ∧
      Vᵀ * V = diagonal (fun k => if 0 < s k then 1 else 0) ∧
      M = U * diagonal s * Vᵀ := by
  let E : Matrix (Fin N) (Fin K) ℝ :=
    Matrix.of fun j k => if j.val = k.val ∧ 0 < lam j then 1 else 0
  let s : Fin K → ℝ := fun k => if h : k.val < N then Real.sqrt (lam ⟨k.val, h⟩) else 0
  let Pi : Fin N → ℝ := fun j => if 0 < lam j then 1 else 0
  let Sinv : Fin N → ℝ := fun j => (Real.sqrt (lam j))⁻¹
  have hs_pos : ∀ k : Fin K, 0 < s k ↔ ∃ h : k.val < N, 0 < lam ⟨k.val, h⟩ := by
    intro k
    by_cases h : k.val < N
    · simp [s, h, Real.sqrt_pos]
    · simp [s, h]
  have hcol : ∀ a j, lam j = 0 → A a j = 0 := by
    intro a j hj
    have h := congrFun (congrFun hA j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hj] at h
    have hle := Finset.single_le_sum (fun b _ => mul_self_nonneg (A b j)) (Finset.mem_univ a)
    rw [h] at hle
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  have hAPi : A * diagonal Pi = A := by
    ext a j
    rw [Matrix.mul_diagonal]
    by_cases h : 0 < lam j
    · simp [Pi, h]
    · have : lam j = 0 := le_antisymm (not_lt.mp h) (hl0 j)
      simp [Pi, h, hcol a j this]
  have hEEt : E * Eᵀ = diagonal Pi := by
    ext j j'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply,
      Matrix.diagonal_apply, Pi]
    by_cases hjj : j = j'
    · subst hjj
      by_cases hl : 0 < lam j
      · have hjK := hpos j hl
        rw [Finset.sum_eq_single ⟨j.val, hjK⟩]
        · simp [hl]
        · intro b _ hb
          have : ¬ (j.val = b.val) := fun h => hb (Fin.ext h.symm)
          simp [this]
        · simp
      · simp [hl]
    · rw [ite_eq_right hjj]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : j.val = k.val
      · have : ¬ (j'.val = k.val) := fun h2 => hjj (Fin.ext (h1.trans h2.symm))
        simp [this]
      · simp [h1]
  have hEtE : Eᵀ * E = diagonal (fun k => if 0 < s k then 1 else 0) := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hkk : k = k'
    · subst hkk
      by_cases hk : ∃ h : k.val < N, 0 < lam ⟨k.val, h⟩
      · obtain ⟨hkN, hl⟩ := hk
        rw [Finset.sum_eq_single ⟨k.val, hkN⟩]
        · simp [hl, (hs_pos k).mpr ⟨hkN, hl⟩]
        · intro b _ hb
          have : ¬ (b.val = k.val) := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      · rw [ite_eq_left rfl, ite_eq_right (fun h => hk ((hs_pos k).mp h))]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : j.val = k.val ∧ 0 < lam j
        · refine absurd ⟨h1.1 ▸ j.isLt, ?_⟩ hk
          have : (⟨k.val, h1.1 ▸ j.isLt⟩ : Fin N) = j := Fin.ext h1.1.symm
          rw [this]
          exact h1.2
        · simp [h1]
    · rw [ite_eq_right hkk]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : j.val = k.val
      · have : ¬ (j.val = k'.val) := fun h2 => hkk (Fin.ext (h1.symm.trans h2))
        simp [this]
      · simp [h1]
  have hPiE : diagonal Pi * E = E := by
    ext j k
    rw [Matrix.diagonal_mul]
    by_cases h : 0 < lam j <;> simp [Pi, E, h]
  have hSE : Eᵀ * diagonal (fun j => Real.sqrt (lam j)) * E = diagonal s := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hkk : k = k'
    · subst hkk
      rw [ite_eq_left rfl]
      by_cases hkN : k.val < N
      · rw [Finset.sum_eq_single ⟨k.val, hkN⟩]
        · by_cases hl : 0 < lam ⟨k.val, hkN⟩
          · simp [hl, s, hkN]
          · have : lam ⟨k.val, hkN⟩ = 0 := le_antisymm (not_lt.mp hl) (hl0 _)
            simp [s, hkN, this]
        · intro b _ hb
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
          split_ifs with h1 <;> first | rfl | exact absurd (Fin.ext h1.1) hb
        · simp
      · rw [show s k = 0 by simp [s, hkN]]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1 : j.val = k.val
        · exact absurd (h1 ▸ j.isLt) hkN
        · simp [h1]
    · rw [ite_eq_right hkk]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : j.val = k'.val ∧ 0 < lam j
      · rw [Finset.sum_eq_single j]
        · have : ¬ (j.val = k.val) := fun h => hkk (Fin.ext (h.symm.trans h1.1))
          simp [this]
        · intro c _ hc
          simp [hc]
        · simp
      · simp [h1]
  have hSinv : diagonal Sinv * diagonal lam * diagonal Sinv = diagonal Pi := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext j
    by_cases h : 0 < lam j
    · have hs : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      simp only [Sinv, Pi, ite_eq_left h]
      field_simp
      linarith [Real.sq_sqrt (hl0 j)]
    · have : lam j = 0 := le_antisymm (not_lt.mp h) (hl0 j)
      simp [Sinv, Pi, this]
  have hmid : diagonal Sinv * diagonal Pi * diagonal (fun j => Real.sqrt (lam j)) *
      diagonal Pi = diagonal Pi := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext j
    by_cases h : 0 < lam j
    · have hs : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      simp only [Sinv, Pi, ite_eq_left h]
      field_simp
    · simp [Pi, h]
  refine ⟨A * diagonal Sinv * E, Pf * E, s, fun k => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : k.val < N <;> simp [s, h, Real.sqrt_nonneg]
  · intro k k' hkk
    by_cases h' : k'.val < N
    · have h : k.val < N := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hkk) h'
      simp only [s, h, h', dite_eq_left]
      exact Real.sqrt_le_sqrt (hanti (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp hkk)))
    · simp only [s, h', dite_eq_right, not_false_eq_true]
      split_ifs <;> simp [Real.sqrt_nonneg]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Eᵀ * (diagonal Sinv * Aᵀ) * (A * diagonal Sinv * E)
        = Eᵀ * (diagonal Sinv * (Aᵀ * A) * diagonal Sinv) * E := by
          simp only [Matrix.mul_assoc]
      _ = Eᵀ * E := by rw [hA, hSinv, Matrix.mul_assoc, hPiE]
      _ = _ := hEtE
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pfᵀ, hP, Matrix.one_mul, hEtE]
  · rw [← hSE, Matrix.transpose_mul]
    calc M = A * Pfᵀ := hM
      _ = A * diagonal Pi * Pfᵀ := by rw [hAPi]
      _ = A * (diagonal Sinv * diagonal Pi * diagonal (fun j => Real.sqrt (lam j)) *
          diagonal Pi) * Pfᵀ := by rw [hmid]
      _ = A * diagonal Sinv * (E * Eᵀ) * diagonal (fun j => Real.sqrt (lam j)) * (E * Eᵀ) *
          Pfᵀ := by rw [hEEt]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

private theorem exists_svd (M : Matrix ι κ ℝ) (K : ℕ) (hrank : M.rank ≤ K) :
    ∃ (U : Matrix ι (Fin K) ℝ) (V : Matrix κ (Fin K) ℝ) (s : Fin K → ℝ),
      (∀ k, 0 ≤ s k) ∧ Antitone s ∧
      Uᵀ * U = diagonal (fun k => if 0 < s k then 1 else 0) ∧
      Vᵀ * V = diagonal (fun k => if 0 < s k then 1 else 0) ∧
      M = U * diagonal s * Vᵀ := by
  classical
  obtain ⟨Pf, lam, hP, hP', hl0, hanti, hA, hcard⟩ := gram_spectral M
  refine exists_svd_of_data M K _ (M * Pf) Pf lam hP hl0 hanti hA
    (by rw [Matrix.mul_assoc, hP', Matrix.mul_one]) ?_
  intro j hj
  let f : Fin (j.val + 1) → {j // lam j ≠ 0} := fun i =>
    ⟨⟨i.val, by omega⟩, (hj.trans_le (hanti (show (⟨i.val, by omega⟩ : Fin _) ≤ j from
      Fin.mk_le_mk.mpr (by omega)))).ne'⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg (fun x => (x.1 : Fin _).val) hab
    exact Fin.ext (by simpa [f] using this)
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at this
  omega

/-- Sum of squared entries. -/
private def frob {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

private theorem frob_eq_trace {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) : frob X = Matrix.trace (X * Xᵀ) := by
  simp [frob, Matrix.trace, Matrix.mul_apply, sq]

private theorem frob_transpose {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℝ) :
    frob Xᵀ = frob X := by
  simp only [frob, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frob_nonneg {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℝ) : 0 ≤ frob X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A matrix whose Gram matrix is a 0/1 diagonal has zero columns where the diagonal is zero. -/
private theorem mul_diagonal_indicator {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (U : Matrix α γ ℝ) (p : γ → Prop) [DecidablePred p]
    (hU : Uᵀ * U = diagonal (fun k => if p k then (1 : ℝ) else 0)) :
    U * diagonal (fun k => if p k then (1 : ℝ) else 0) = U := by
  ext a k
  rw [Matrix.mul_diagonal]
  by_cases hk : p k
  · simp [hk]
  · have h := congrFun (congrFun hU k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, hk,
      ite_false] at h
    have hle := Finset.single_le_sum (fun b _ => mul_self_nonneg (U b k)) (Finset.mem_univ a)
    rw [h] at hle
    simp [hk, mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))]

/-- Multiplying by a matrix with 0/1 diagonal Gram matrix does not increase the sum of squares. -/
private theorem frob_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (X : Matrix α β ℝ) (U : Matrix β γ ℝ) (p : γ → Prop)
    [DecidablePred p] (hU : Uᵀ * U = diagonal (fun k => if p k then (1 : ℝ) else 0)) :
    frob (X * U) ≤ frob X := by
  classical
  have hd := mul_diagonal_indicator U p hU
  set P := U * Uᵀ
  have hPP : P * P = P := by
    calc U * Uᵀ * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, hd]
  have hPt : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  set Q := 1 - P
  have hQQ : Q * Qᵀ = Q := by
    simp only [Q, Matrix.transpose_sub, Matrix.transpose_one, hPt, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have h1 : frob X - frob (X * U) = frob (X * Q) := by
    have e : X * Q * (X * Q)ᵀ = X * Xᵀ - X * U * (X * U)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc X * Q * (Qᵀ * Xᵀ) = X * (Q * Qᵀ) * Xᵀ := by simp only [Matrix.mul_assoc]
        _ = X * Q * Xᵀ := by rw [hQQ]
        _ = X * Xᵀ - X * U * (Uᵀ * Xᵀ) := by
          simp only [Q, P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [frob_eq_trace, frob_eq_trace, frob_eq_trace, e, Matrix.trace_sub]
  linarith [frob_nonneg (X * Q)]

/-- The singular values of a factorized matrix are bounded by the product of the factors'
Frobenius norms. -/
private theorem sum_sv_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K K' : ℕ} (M : Matrix ι κ ℝ) (U : Matrix ι (Fin K) ℝ) (V : Matrix κ (Fin K) ℝ)
    (s : Fin K → ℝ) (hs : ∀ k, 0 ≤ s k)
    (hU : Uᵀ * U = diagonal (fun k => if 0 < s k then 1 else 0))
    (hV : Vᵀ * V = diagonal (fun k => if 0 < s k then 1 else 0))
    (hM : M = U * diagonal s * Vᵀ) (A : Matrix ι (Fin K') ℝ) (B : Matrix (Fin K') κ ℝ)
    (hAB : A * B = M) : ∑ k, s k ≤ Real.sqrt (frob A * frob B) := by
  classical
  have hdiag : Uᵀ * M * V = diagonal s := by
    rw [hM]
    calc Uᵀ * (U * diagonal s * Vᵀ) * V = (Uᵀ * U) * diagonal s * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal s := by
          rw [hU, hV, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          ext k
          by_cases h : 0 < s k
          · simp [h]
          · have : s k = 0 := le_antisymm (not_lt.mp h) (hs k)
            simp [this]
  have htr : ∑ k, s k = ∑ j, ∑ k, (Aᵀ * U) j k * (B * V) j k := by
    have h1 : Matrix.trace (Uᵀ * M * V) = ∑ k, s k := by rw [hdiag, Matrix.trace_diagonal]
    have h2 : Uᵀ * M * V = (Aᵀ * U)ᵀ * (B * V) := by
      rw [← hAB, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [← h1, h2]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := (Aᵀ * U)ᵀ),
      Matrix.transpose_apply]
    exact Finset.sum_comm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ :
      Finset (Fin K' × Fin K)) (fun x => (Aᵀ * U) x.1 x.2) (fun x => (B * V) x.1 x.2)
  simp only [Finset.sum_product] at hcs
  have hA : ∑ j, ∑ k, (Aᵀ * U) j k ^ 2 ≤ frob A := by
    have := frob_mul_le Aᵀ U (fun k => 0 < s k) hU
    rwa [frob_transpose] at this
  have hB : ∑ j, ∑ k, (B * V) j k ^ 2 ≤ frob B :=
    frob_mul_le B V (fun k => 0 < s k) hV
  rw [← htr] at hcs
  have hT : 0 ≤ ∑ k, s k := Finset.sum_nonneg fun k _ => hs k
  rw [← Real.sqrt_sq hT]
  refine Real.sqrt_le_sqrt ?_
  calc (∑ k, s k) ^ 2 ≤ (∑ j, ∑ k, (Aᵀ * U) j k ^ 2) * ∑ j, ∑ k, (B * V) j k ^ 2 := hcs
    _ ≤ frob A * frob B := mul_le_mul hA hB
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (frob_nonneg A)

private theorem rowsSq_none {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : rowsSq A none = frob A := by
  simp [rowsSq, frob]

private theorem frob_loadings {n J M L K : ℕ} (R : Parameters n J M L K) :
    frob (loadings R) = rowsSq R.nb.alpha none + rowsSq R.zi.alpha none := by
  simp only [rowsSq_none, frob, loadings, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, Finset.sum_add_distrib]
  ring

private theorem col_sq {α γ : Type*} [Fintype α] [DecidableEq γ] (U : Matrix α γ ℝ)
    (d : γ → ℝ) (hU : Uᵀ * U = diagonal d) (k : γ) : ∑ i, U i k ^ 2 = d k := by
  have h := congrFun (congrFun hU k) k
  simpa [Matrix.mul_apply, sq] using h

private theorem exists_svdResplit {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) (y : Fin n × Fin J → ℕ) (hW : 0 < w.W) (ha : 0 < w.alpha) :
    ∃ Q : Parameters n J M L K, SVDResplit w P Q ∧
        Q.W * Q.nb.alpha = P.W * P.nb.alpha ∧
        Q.W * Q.zi.alpha = P.W * P.zi.alpha ∧
        (∀ k l : Fin K, k ≠ l →
          (∑ i, Q.W i k * Q.W i l) = 0 ∧
          (∑ cj : Bool × Fin J, loadings Q k cj * loadings Q l cj) = 0) ∧
        Q.countLaw D = P.countLaw D ∧ Q.logLikelihood D y = P.logLikelihood D y ∧
        (∀ R : Parameters n J M L K,
          R.W * R.nb.alpha = P.W * P.nb.alpha →
          R.W * R.zi.alpha = P.W * P.zi.alpha →
          (w.W : ℝ) * rowsSq Q.W none +
              (w.alpha : ℝ) * (rowsSq Q.nb.alpha none + rowsSq Q.zi.alpha none) ≤
            (w.W : ℝ) * rowsSq R.W none +
              (w.alpha : ℝ) * (rowsSq R.nb.alpha none + rowsSq R.zi.alpha none)) ∧
        Q.penalty D w ≤ P.penalty D w ∧
        P.penalizedLogLikelihood D w y ≤ Q.penalizedLogLikelihood D w y := by
  classical
  set Mx := P.W * loadings P with hMx
  have hrank : Mx.rank ≤ K := (rank_mul_le_left _ _).trans (rank_le_width _)
  obtain ⟨U, V, s, hs0, hanti, hU, hV, hM⟩ := exists_svd Mx K hrank
  have ha' : (0 : ℝ) < w.W := hW
  have hb' : (0 : ℝ) < w.alpha := ha
  set a : ℝ := (w.W : ℝ)
  set b : ℝ := (w.alpha : ℝ)
  set c1 : ℝ := (b / a) ^ (1 / 4 : ℝ) with hc1
  set c2 : ℝ := (a / b) ^ (1 / 4 : ℝ) with hc2
  have hc1p : 0 < c1 := Real.rpow_pos_of_pos (div_pos hb' ha') _
  have hc2p : 0 < c2 := Real.rpow_pos_of_pos (div_pos ha' hb') _
  have hc : c1 * c2 = 1 := by
    rw [hc1, hc2, ← Real.mul_rpow (div_pos hb' ha').le (div_pos ha' hb').le,
      div_mul_div_comm, mul_comm b a, div_self (mul_pos ha' hb').ne', Real.one_rpow]
  have hc4 : c1 ^ 4 = b / a := by
    rw [hc1, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb' ha').le]
    norm_num
  set QW : Matrix (Fin n) (Fin K) ℝ := c1 • (U * diagonal (fun k => Real.sqrt (s k)))
  set QL : Matrix (Fin K) (Bool × Fin J) ℝ := c2 • (diagonal (fun k => Real.sqrt (s k)) * Vᵀ)
  let Q : Parameters n J M L K :=
    { W := QW, nb := { P.nb with alpha := fun k j => QL k (false, j) },
      zi := { P.zi with alpha := fun k j => QL k (true, j) }, zeta := P.zeta }
  have hloadQ : loadings Q = QL := by
    ext k ⟨c, j⟩
    cases c <;> rfl
  have hsq : diagonal (fun k => Real.sqrt (s k)) * diagonal (fun k => Real.sqrt (s k)) =
      diagonal s := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext k
    exact Real.mul_self_sqrt (hs0 k)
  have hprod : QW * QL = Mx := by
    rw [hM]
    simp only [QW, QL, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.mul_assoc U, ← Matrix.mul_assoc (diagonal _), hsq, Matrix.mul_assoc,
      mul_comm c2 c1, hc, one_smul]
  have hprodQ : Q.W * loadings Q = P.W * loadings P := by rw [hloadQ]; exact hprod
  have hsplit : ∀ (R : Parameters n J M L K), R.W * loadings R = P.W * loadings P ↔
      R.W * R.nb.alpha = P.W * P.nb.alpha ∧ R.W * R.zi.alpha = P.W * P.zi.alpha := by
    intro R
    constructor
    · intro h
      constructor
      · ext i j
        simpa [Matrix.mul_apply, loadings] using congrFun (congrFun h i) (false, j)
      · ext i j
        simpa [Matrix.mul_apply, loadings] using congrFun (congrFun h i) (true, j)
    · rintro ⟨h1, h2⟩
      ext i ⟨c, j⟩
      cases c
      · simpa [Matrix.mul_apply, loadings] using congrFun (congrFun h1 i) j
      · simpa [Matrix.mul_apply, loadings] using congrFun (congrFun h2 i) j
  obtain ⟨hnb, hzi⟩ := (hsplit Q).mp hprodQ
  have hcount : Q.countLaw D = P.countLaw D :=
    Parameters.countLaw_congr Q P D (by simp [Channel.predictor, Q, hnb])
      (by simp [Channel.predictor, Q, hzi]) rfl
  have hll : Q.logLikelihood D y = P.logLikelihood D y := by
    rw [Parameters.logLikelihood, hcount, Parameters.logLikelihood]
  set T := ∑ k, s k
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => hs0 k
  have hfQW : frob QW = c1 ^ 2 * T := by
    have hcol := col_sq U _ hU
    simp only [frob, QW, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, mul_pow,
      Real.sq_sqrt (hs0 _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcol k]
    by_cases h : 0 < s k
    · simp [h]
    · have : s k = 0 := le_antisymm (not_lt.mp h) (hs0 k)
      simp [this]
  have hfQL : frob QL = c2 ^ 2 * T := by
    have hcol := col_sq V _ hV
    simp only [frob, QL, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.transpose_apply,
      smul_eq_mul, mul_pow, Real.sq_sqrt (hs0 _)]
    simp only [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcol k]
    by_cases h : 0 < s k
    · simp [h]
    · have : s k = 0 := le_antisymm (not_lt.mp h) (hs0 k)
      simp [this]
  have hopt : ∀ R : Parameters n J M L K,
      R.W * R.nb.alpha = P.W * P.nb.alpha →
      R.W * R.zi.alpha = P.W * P.zi.alpha →
      a * rowsSq Q.W none + b * (rowsSq Q.nb.alpha none + rowsSq Q.zi.alpha none) ≤
        a * rowsSq R.W none + b * (rowsSq R.nb.alpha none + rowsSq R.zi.alpha none) := by
    intro R h1 h2
    have hR : R.W * loadings R = Mx := (hsplit R).mpr ⟨h1, h2⟩
    have hTle := sum_sv_le Mx U V s hs0 hU hV hM R.W (loadings R) hR
    rw [← frob_loadings, ← frob_loadings, rowsSq_none, rowsSq_none, hloadQ]
    change a * frob QW + b * frob QL ≤ _
    rw [hfQW, hfQL]
    set FA := frob R.W
    set FB := frob (loadings R)
    have hFA : 0 ≤ FA := frob_nonneg _
    have hFB : 0 ≤ FB := frob_nonneg _
    set x := Real.sqrt FA
    set z := Real.sqrt FB
    have hx : x ^ 2 = FA := Real.sq_sqrt hFA
    have hz : z ^ 2 = FB := Real.sq_sqrt hFB
    have hxz : Real.sqrt (FA * FB) = x * z := Real.sqrt_mul hFA FB
    rw [hxz] at hTle
    set u := c1 ^ 2
    set v := c2 ^ 2
    have huv : u * v = 1 := by simp only [u, v, ← mul_pow, hc, one_pow]
    have hu2 : a * u ^ 2 = b := by
      simp only [u, ← pow_mul]
      rw [show 2 * 2 = 4 from rfl, hc4]
      field_simp
    have hbv : b * v = a * u := by
      rw [← hu2]
      linear_combination (a * u) * huv
    have hu0 : 0 < u := by positivity
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    rw [← hx, ← hz, ← hu2]
    have key : a * (u * T) + a * u ^ 2 * (v * T) = 2 * (a * u) * T := by
      have : a * u ^ 2 * v = a * u := by linear_combination (a * u) * huv
      linear_combination T * this
    rw [key]
    have h3 : 2 * (a * u) * T ≤ 2 * (a * u) * (x * z) :=
      mul_le_mul_of_nonneg_left hTle (by positivity)
    nlinarith [mul_nonneg ha'.le (sq_nonneg (x - u * z))]
  refine ⟨Q, ⟨rfl, rfl, rfl, rfl, rfl, U, V, s, hs0, hanti, hU, hV, hM, rfl, hloadQ⟩,
    hnb, hzi, fun k l hkl => ⟨?_, ?_⟩, hcount, hll, hopt, ?_, ?_⟩
  · have h : QWᵀ * QW = (c1 * c1) • (diagonal (fun k => Real.sqrt (s k)) * (Uᵀ * U) *
        diagonal (fun k => Real.sqrt (s k))) := by
      simp only [QW, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have := congrFun (congrFun h k) l
    rw [hU, diagonal_mul_diagonal, diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ hkl, smul_zero] at this
    simpa [Matrix.mul_apply, Q] using this
  · have h : QL * QLᵀ = (c2 * c2) • (diagonal (fun k => Real.sqrt (s k)) * (Vᵀ * V) *
        diagonal (fun k => Real.sqrt (s k))) := by
      simp only [QL, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
    have := congrFun (congrFun h k) l
    rw [hV, diagonal_mul_diagonal, diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ hkl, smul_zero] at this
    rw [hloadQ]
    simpa [Matrix.mul_apply] using this
  · have h := hopt P rfl rfl
    simp only [Parameters.penalty]
    change _ + _ + a / 2 * _ + b / 2 * _ + _ ≤ _ + _ + a / 2 * _ + b / 2 * _ + _
    simp only [Q]
    linarith
  · have h := hopt P rfl rfl
    simp only [Parameters.penalizedLogLikelihood, hll]
    simp only [Parameters.penalty]
    change _ - (_ + _ + a / 2 * _ + b / 2 * _ + _) ≤ _ - (_ + _ + a / 2 * _ + b / 2 * _ + _)
    simp only [Q]
    linarith


end SVD

/-- ZINB-WaVE regression and penalized estimation. The NB law has the stated Gamma mass,
mean and variance, and tends to Poisson as inverse dispersion grows. An independent Bernoulli
structural-zero gate gives the ZINB law. Conditional on fixed covariates, offsets and parameters,
the cell–gene counts are independent. Exponential and logistic links supply the two regressions
and gene-wise dispersions; marked constant-one columns supply unpenalized gene and cell
intercepts, whose additive surface is identifiable only up to a constant.

The objective is joint log likelihood minus the five-term Frobenius/sample-variance penalty,
with balanced weights. Sample variance requires at least two genes, and normalization requires
nonempty cells. Common shifts of log dispersions leave this penalty unchanged. Nonconcavity
is asserted as failure in general, rather than for every degenerate design. Estimation targets
local maxima; it does not guarantee a global maximum or existence for every count array.
For strictly positive factor weights, SVD re-splitting treats `α = (αμ, απ)` jointly with the
shared `W`, preserving both predictors and making the columns of `W` and the concatenated `αᵀ`
orthogonal. The reciprocal fourth-root scalings minimize the weighted factor penalty among
factorizations of the same joint product. Re-splitting therefore cannot increase the full penalty
or decrease the penalized objective.

Source: D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit and J.-P. Vert,
"A general and flexible method for signal extraction from single-cell RNA-seq data",
Nature Communications 9 (2018), 284, Methods, "ZINB-WaVE model", equations (1)–(5)
(NB variance: (2); ZINB mass: (3)), and "ZINB-WaVE estimation procedure", Lemma 1,
https://doi.org/10.1038/s41467-017-02554-5, PMCID PMC5773593. -/
public theorem model_and_penalized_likelihood
    (n J M L K : ℕ) (hn : 0 < n) (hJ : 2 ≤ J)
    (D : Design n J M L) (P : Parameters n J M L K)
    (w : Weights) (ε : ℝ≥0) (y : Fin n × Fin J → ℕ) :
    (∀ (μ θ : ℝ), 0 ≤ μ → 0 < θ →
      IsProbabilityMeasure (negBinomialMeasure θ μ) ∧
      (∀ k : ℕ, (negBinomialMeasure θ μ).real {k} =
        Real.Gamma (k + θ) / (Real.Gamma (k + 1) * Real.Gamma θ) *
          (θ / (θ + μ)) ^ θ * (μ / (μ + θ)) ^ k) ∧
      (∫ k : ℕ, (k : ℝ) ∂negBinomialMeasure θ μ) = μ ∧
      variance (fun k : ℕ => (k : ℝ)) (negBinomialMeasure θ μ) = μ + μ ^ 2 / θ) ∧
    (∀ (μ : ℝ≥0) (k : ℕ), Tendsto
      (fun θ : ℝ => (negBinomialMeasure θ μ).real {k}) atTop
      (𝓝 ((poissonMeasure μ).real {k}))) ∧
    (∀ (μ θ : ℝ) (p : unitInterval), 0 ≤ μ → 0 < θ →
      IsProbabilityMeasure (zinbMeasure p θ μ) ∧
      zinbMeasure p θ μ =
        ((bernoulliMeasure true false p).prod (negBinomialMeasure θ μ)).map
          (fun z : Bool × ℕ => if z.1 then 0 else z.2) ∧
      (∀ k : ℕ, (zinbMeasure p θ μ).real {k} =
        (if k = 0 then (p : ℝ) else 0) + (1 - (p : ℝ)) *
          (negBinomialMeasure θ μ).real {k})) ∧
    IsProbabilityMeasure (P.countLaw D) ∧
    iIndepFun (fun ij : Fin n × Fin J => fun z : (Fin n × Fin J → ℕ) => z ij)
      (P.countLaw D) ∧
    (∀ ij : Fin n × Fin J,
      HasLaw (fun z : (Fin n × Fin J → ℕ) => z ij)
        (zinbMeasure (P.gate D ij.1 ij.2) (P.size ij.2) (P.mean D ij.1 ij.2))
        (P.countLaw D)) ∧
    (∀ i j, 0 < P.mean D i j ∧ 0 < P.size j ∧
      0 < (P.gate D i j : ℝ) ∧ (P.gate D i j : ℝ) < 1 ∧
      Real.log (P.mean D i j) =
        (D.X * P.nb.beta + (D.V * P.nb.gamma)ᵀ + P.W * P.nb.alpha + D.meanOffset) i j ∧
      Real.log ((P.gate D i j : ℝ) / (1 - (P.gate D i j : ℝ))) =
        (D.X * P.zi.beta + (D.V * P.zi.gamma)ᵀ + P.W * P.zi.alpha + D.gateOffset) i j ∧
      Real.log (P.size j) = P.zeta j) ∧
    (∀ (a : Fin M), D.xIntercept = some a → ∀ i j,
      D.X i a * P.nb.beta a j = P.nb.beta a j ∧
      D.X i a * P.zi.beta a j = P.zi.beta a j) ∧
    (∀ (b : Fin L), D.vIntercept = some b → ∀ i j,
      D.V j b * P.nb.gamma b i = P.nb.gamma b i ∧
      D.V j b * P.zi.gamma b i = P.zi.gamma b i) ∧
    (∀ (b b' : Fin J → ℝ) (g g' : Fin n → ℝ),
      (∀ i j, b' j + g' i = b j + g i) ↔
        ∃ c : ℝ, (∀ j, b' j = b j + c) ∧ ∀ i, g' i = g i - c) ∧
    P.logLikelihood D y =
      ∑ i, ∑ j, Real.log ((zinbMeasure (P.gate D i j) (P.size j)
        (P.mean D i j)).real {y (i, j)}) ∧
    P.penalty D w =
      (w.beta : ℝ) / 2 * (rowsSq P.nb.beta D.xIntercept + rowsSq P.zi.beta D.xIntercept) +
      (w.gamma : ℝ) / 2 * (rowsSq P.nb.gamma D.vIntercept + rowsSq P.zi.gamma D.vIntercept) +
      (w.W : ℝ) / 2 * rowsSq P.W none +
      (w.alpha : ℝ) / 2 * (rowsSq P.nb.alpha none + rowsSq P.zi.alpha none) +
      (w.zeta : ℝ) / 2 *
        ((∑ j, (P.zeta j - (∑ t, P.zeta t) / J) ^ 2) / ((J : ℝ) - 1)) ∧
    (∀ c : ℝ, ({P with zeta := fun j => P.zeta j + c} : Parameters n J M L K).penalty D w =
      P.penalty D w) ∧
    (∀ c : ℝ, popVar (fun _ : Fin J => c) = 0) ∧
    ((balancedWeights n J ε).beta : ℝ) = (ε : ℝ) / J ∧
    ((balancedWeights n J ε).alpha : ℝ) = (ε : ℝ) / J ∧
    ((balancedWeights n J ε).gamma : ℝ) = (ε : ℝ) / n ∧
    ((balancedWeights n J ε).W : ℝ) = (ε : ℝ) / n ∧
    (balancedWeights n J ε).zeta = ε ∧
    P.penalizedLogLikelihood D w y = P.logLikelihood D y - P.penalty D w ∧
    (∀ c : Coordinates n J M L K, c ∈ localEstimates D w y ↔
      (∃ S ∈ 𝓝 c, ∀ q ∈ S,
        (parameters q).penalizedLogLikelihood D w y ≤
          (parameters c).penalizedLogLikelihood D w y) ∧
      ∀ k l : Fin K, k ≠ l →
        (∑ i, (parameters c).W i k * (parameters c).W i l) = 0 ∧
        (∑ cj : Bool × Fin J,
          loadings (parameters c) k cj * loadings (parameters c) l cj) = 0) ∧
    (∃ (D₀ : Design 1 2 1 1) (y₀ : Fin 1 × Fin 2 → ℕ) (ε₀ : ℝ≥0),
      0 < ε₀ ∧ ¬ ConcaveOn ℝ Set.univ
        (fun c : Coordinates 1 2 1 1 1 =>
          (parameters c).penalizedLogLikelihood D₀ (balancedWeights 1 2 ε₀) y₀)) ∧
    (0 < w.W → 0 < w.alpha →
      ∃ Q : Parameters n J M L K, SVDResplit w P Q ∧
        Q.W * Q.nb.alpha = P.W * P.nb.alpha ∧
        Q.W * Q.zi.alpha = P.W * P.zi.alpha ∧
        (∀ k l : Fin K, k ≠ l →
          (∑ i, Q.W i k * Q.W i l) = 0 ∧
          (∑ cj : Bool × Fin J, loadings Q k cj * loadings Q l cj) = 0) ∧
        Q.countLaw D = P.countLaw D ∧ Q.logLikelihood D y = P.logLikelihood D y ∧
        (∀ R : Parameters n J M L K,
          R.W * R.nb.alpha = P.W * P.nb.alpha →
          R.W * R.zi.alpha = P.W * P.zi.alpha →
          (w.W : ℝ) * rowsSq Q.W none +
              (w.alpha : ℝ) * (rowsSq Q.nb.alpha none + rowsSq Q.zi.alpha none) ≤
            (w.W : ℝ) * rowsSq R.W none +
              (w.alpha : ℝ) * (rowsSq R.nb.alpha none + rowsSq R.zi.alpha none)) ∧
        Q.penalty D w ≤ P.penalty D w ∧
        P.penalizedLogLikelihood D w y ≤ Q.penalizedLogLikelihood D w y)
    := by
  have hJ0 : 0 < J := by omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := balancedWeights_coe (n := n) (J := J) ε
  exact ⟨fun μ θ hμ hθ => negBinomial_facts μ θ hμ hθ, negBinomial_tendsto_poisson,
    fun μ θ p hμ hθ => zinb_facts μ θ p hμ hθ, inferInstance, countLaw_iIndepFun P D,
    countLaw_hasLaw P D, link_identities P D, (intercept_rows P D).1, (intercept_rows P D).2,
    fun b b' g g' => intercept_surface_iff hn hJ0 b b' g g', logLikelihood_eq_sum_zinb P D y,
    penalty_eq_sum P D w, fun c => P.penalty_add_logSize D w c, popVar_const_eq_zero hJ0,
    hb1, hb2, hb3, hb4, hb5, rfl, mem_localEstimates_iff D w y, exists_not_concaveOn,
    fun hW ha => exists_svdResplit P D w y hW ha⟩

end WantedExt.Biology.ZINBWaVEWanted
