/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.LinearAlgebra.Matrix.KyFanTrace
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

/-!
# The approximate factor model of large dimensions and its principal components estimator

Bai's factor model: for `i = 1, …, N` and `t = 1, …, T`,

`X i t = ⟪λ i, F t⟫ + e i t`,

with `r` unobserved factors `F t`, nonrandom loadings `λ i` and idiosyncratic errors `e i t`.
`commonComponent` is `⟪λ i, F t⟫`, and `observed` is the data. In matrix form the data matrix
is `T × N`, as `dataMatrix` builds it.

The principal components estimator minimizes `(N T)⁻¹ ∑ (X i t - ⟪λ i, F t⟫)²` over loadings
and factors subject to `Fᵀ F / T = 1`. `Domains.Economics.PrincipalComponents` proves that, for
positive `N`, `T` and `1 ≤ r ≤ T`, one solution uses `√T` times the eigenvectors of `X Xᵀ` for
the `r` largest eigenvalues, with `Λ̃ᵀ = F̃ᵀ X / T`; `pcFactors`, `pcLoadings` and `pcCommon` are
those three matrices, all computed from `X` through `Matrix.IsHermitian.leadingFrame`, and
`eigenvalueMatrix` is the diagonal matrix `V_NT` of the `r` largest eigenvalues of
`(N T)⁻¹ X Xᵀ` in decreasing order. `pcFactors_transpose_mul_self` and `mul_pcFactors` record that
`F̃` is normalized and made of eigenvectors of `X Xᵀ` for the diagonal entries of `(N T) • V_NT`.

`BaiAssumptions` collects the source's Assumptions A to G. They are asymptotic, so they are
stated along a *path* of sample sizes: `size n = (bigN n, bigT n)` with `min (bigN n) (bigT n)`
tending to infinity, so that both dimensions tend to infinity along one sequence. A path
restricted further, by a condition such as `√N / T → 0`, is a path satisfying that condition in
addition; the structure does not impose one. The data at index `n` live on one probability
space `Ω`, as in `MathlibExt.Probability.Statistics.Survival.CoxAsymptoticsVector`.

Vectors of factors and loadings are `EuclideanSpace ℝ (Fin r)`, so that `‖·‖` is the Euclidean
norm the source uses; matrices carry the Frobenius norm `(tr AᵀA)^(1/2)`, which is the source's
`‖A‖`. Convergence in probability is `MeasureTheory.TendstoInMeasure` and convergence in
distribution `MeasureTheory.TendstoInDistribution`, both at `Filter.atTop` along the path.

Two points the source leaves implicit are explicit fields. Its moment bounds assert that the
moments are finite, where a Bochner integral of a non-integrable function is `0`, so
`F_memLp` and `e_memLp` carry the finiteness. Its `Γ_t` and `Φ_i` are defined as limits, so
`capGamma_limit` and `capPhi_limit` tie them to those limits rather than leaving them free;
the limit variables of the two central limit theorems are parameters whose laws
`Zcross_law` and `Ztime_law` fix, as `AndersenGillVector` does in the Cox file.

This module proves normalization and the eigenvector equation, not the asymptotic results.
The source’s limit theorems are the
separate pages *Asymptotic normality of estimated factors* and *Limiting distributions of
loadings and common components*.

## References

[J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, model (2)–(3), the
principal components estimator, the limit concepts and Assumptions A–D; §3, Assumptions
E–G)][bai2003inferential].
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.FactorModel

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

variable {Ω : Type*} {r N T : ℕ}

/-! ### The model -/

/-- The common component `C i t = ⟪λ i, F t⟫` of the factor model: the part of the data
explained by the factors.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (2))][bai2003inferential]. -/
noncomputable def commonComponent (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (i : Fin N) (t : Fin T) : ℝ :=
  inner ℝ (lam i) (F t)

/-- The observed data `X i t = ⟪λ i, F t⟫ + e i t` of the factor model.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (2))][bai2003inferential]. -/
noncomputable def observed (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ)
    (i : Fin N) (t : Fin T) : ℝ :=
  commonComponent lam F i t + e i t

/-- The data as the `T × N` matrix `X` of the source, whose `(t, i)` entry is `X i t`.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, the matrix notation of the
paragraph after model (3))][bai2003inferential]. -/
noncomputable def dataMatrix (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ) :
    Matrix (Fin T) (Fin N) ℝ :=
  fun t i => observed lam F e i t

/-- The factors as the `T × r` matrix `F⁰` of the source.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, the matrix notation of the paragraph after model (3))][bai2003inferential]. -/
def factorMatrix (F : Fin T → EuclideanSpace ℝ (Fin r)) : Matrix (Fin T) (Fin r) ℝ :=
  fun t k => F t k

/-- The loadings as the `N × r` matrix `Λ⁰` of the source.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, the matrix notation of the paragraph after model (3))][bai2003inferential]. -/
def loadingMatrix (lam : Fin N → EuclideanSpace ℝ (Fin r)) : Matrix (Fin N) (Fin r) ℝ :=
  fun i k => lam i k

/-- The data matrix is the common component plus the errors, `X = F⁰ Λ⁰ᵀ + e`, the source's
matrix form of the model.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the matrix
notation of the paragraph after model (3))][bai2003inferential]. -/
theorem dataMatrix_eq (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ) :
    dataMatrix lam F e =
      factorMatrix F * (loadingMatrix lam)ᵀ + Matrix.of fun t i => e i t := by
  ext t i
  simp [dataMatrix, observed, commonComponent, factorMatrix, loadingMatrix, Matrix.mul_apply,
    PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-! ### The principal components estimator -/

/-- The estimated factors `F̃`: `√T` times orthonormal eigenvectors of `X Xᵀ` for its `r`
largest eigenvalues, as the `T × r` matrix whose `j`-th column is `√T • v j`. The eigenvectors
are `Matrix.IsHermitian.leadingFrame`, which orders them by nonincreasing eigenvalue with
multiplicity. `pcFactors_transpose_mul_self` and `mul_pcFactors` record that this is a
normalized factor matrix made of eigenvectors. For `1 ≤ r`, by
`WantedExt.Economics.principal_components_solve_factor_least_squares` it therefore minimizes
the factor least-squares criterion under `Fᵀ F / T = 1`. For `r = 0` this is immediate, since
the factor matrix has no columns. When an eigenvalue is repeated the
source's estimator is any such matrix, and this is one of them.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def pcFactors (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    Matrix (Fin T) (Fin r) ℝ :=
  Real.sqrt (T : ℝ) • (Matrix.isHermitian_mul_conjTranspose_self X).leadingFrame hrT

/-- The estimated loadings `Λ̃`, the `N × r` matrix with `Λ̃ᵀ = F̃ᵀ X / T`.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def pcLoadings (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    Matrix (Fin N) (Fin r) ℝ :=
  ((T : ℝ)⁻¹ • ((pcFactors X hrT)ᵀ * X))ᵀ

/-- The estimated common components `C̃ = F̃ Λ̃ᵀ`, as a `T × N` matrix.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def pcCommon (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    Matrix (Fin T) (Fin N) ℝ :=
  pcFactors X hrT * (pcLoadings X hrT)ᵀ

/-- The matrix `V_NT`: the diagonal matrix of the `r` largest eigenvalues of `(N T)⁻¹ X Xᵀ` in
decreasing order.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def eigenvalueMatrix (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun j => ((N : ℝ) * (T : ℝ))⁻¹ *
    LinearMap.IsSymmetric.eigenvalues
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_mul_conjTranspose_self X))
      finrank_euclideanSpace_fin (Fin.castLE hrT j)

/-- The estimated factors are normalized as the source's least-squares problem requires:
`F̃ᵀ F̃ = T • 1`, that is `F̃ᵀ F̃ / T = I_r`.

Source: derived here. -/
theorem pcFactors_transpose_mul_self (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    (pcFactors X hrT)ᵀ * pcFactors X hrT = (T : ℝ) • 1 := by
  rw [pcFactors, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.IsHermitian.leadingFrame_orthonormal, smul_smul,
    Real.mul_self_sqrt (Nat.cast_nonneg T)]

/-- The columns of the estimated factors are eigenvectors of `X Xᵀ` for the diagonal entries
of `(N T) • V_NT`: `X Xᵀ F̃ = F̃ (N T • V_NT)`.

Source: derived here. -/
theorem mul_pcFactors (X : Matrix (Fin T) (Fin N) ℝ) (hrT : r ≤ T) :
    X * Xᵀ * pcFactors X hrT =
      pcFactors X hrT * (((N : ℝ) * (T : ℝ)) • eigenvalueMatrix X hrT) := by
  by_cases hNT : (N : ℝ) * (T : ℝ) = 0
  · rcases mul_eq_zero.mp hNT with hN | hT
    · have hN0 : N = 0 := by exact_mod_cast hN
      subst hN0
      have hX : X * Xᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
      rw [hX, hNT, zero_smul, Matrix.zero_mul, Matrix.mul_zero]
    · have hT0 : T = 0 := by exact_mod_cast hT
      subst hT0
      exact Subsingleton.elim _ _
  · have hXh : X * Xᵀ = X * Xᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hXh, pcFactors, Matrix.mul_smul, Matrix.IsHermitian.mul_leadingFrame, Matrix.smul_mul,
      eigenvalueMatrix, ← Matrix.diagonal_smul]
    congr 3
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNT, one_mul]

/-! ### A path of sample sizes -/

/-- A path of sample sizes along which the source's limits are taken: the pair
`(bigN n, bigT n)` with `min (bigN n) (bigT n) → ∞`, so that `N` and `T` go to infinity
simultaneously. A path restricted by a further condition, such as `√N / T → 0`, satisfies that
condition in addition.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
on the limit concepts)][bai2003inferential]. -/
structure IsSizePath (bigN bigT : ℕ → ℕ) : Prop where
  /-- Both sample sizes grow without bound along the path. -/
  tendsto_min : Tendsto (fun n => min (bigN n) (bigT n)) atTop atTop

/-! ### Assumptions A to G -/

/-- **Bai's Assumptions A to G** for the approximate factor model along a path of sample sizes.

The data at index `n` of the path are the factors `F n ω t`, the nonrandom loadings
`lam n i` and the errors `e n ω i t`, on one probability space `Ω`; `M` is the constant the
source fixes throughout, `lamBar` the bound on the loadings, `sigF` and `sigLam` the limits
`Σ_F` and `Σ_Λ`, `gamma`, `tau` and `tauJoint` the correlations the source's conditions name,
`capGamma` and `capPhi` its `Γ_t` and `Φ_i`, and `Zcross`, `Ztime` the limit variables of its
two central limit theorems. Each field is one clause of the source, except `F_memLp` and
`e_memLp`, which carry the finiteness its moment bounds assert:

* `A`: `E‖F_t‖⁴ ≤ M`, and `T⁻¹ ∑_t F_t F_tᵀ → Σ_F` in probability, with `Σ_F` positive
  definite;
* `B`: `‖λ_i‖ ≤ lamBar`, and `‖Λᵀ Λ / N - Σ_Λ‖ → 0`, with `Σ_Λ` positive definite;
* `C`: `E e_it = 0`, `E|e_it|⁸ ≤ M`, and the five bounds on the averaged correlations, with
  `gamma` the time correlations `γ_N(s,t)`, `tau` the cross-section bound `|τ_ij|` and
  `tauJoint` the joint correlations `τ_ij,ts`;
* `D`: `E(N⁻¹ ∑_i ‖T^{-1/2} ∑_t F_t e_it‖²) ≤ M`;
* `E`: `∑_s |γ_N(s,t)| ≤ M` for each `t`, and `∑_k |τ_ki| ≤ M` for each `i`;
* `F`: the two bounds of the source's Assumption F, and its two central limit theorems, whose
  limits are centred Gaussian with the covariances `capGamma t` and `capPhi i` that
  `capGamma_limit` and `capPhi_limit` define;
* `G`: the eigenvalues of `Σ_Λ Σ_F` are distinct, as separability of its characteristic
  polynomial.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, Assumptions
A–D; §3, Assumptions E–G)][bai2003inferential]. -/
structure BaiAssumptions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℕ) (bigN bigT : ℕ → ℕ)
    (F : (n : ℕ) → Ω → Fin (bigT n) → EuclideanSpace ℝ (Fin r))
    (lam : (n : ℕ) → Fin (bigN n) → EuclideanSpace ℝ (Fin r))
    (e : (n : ℕ) → Ω → Fin (bigN n) → Fin (bigT n) → ℝ)
    (M lamBar : ℝ) (sigF sigLam : Matrix (Fin r) (Fin r) ℝ)
    (gamma : (n : ℕ) → Fin (bigT n) → Fin (bigT n) → ℝ)
    (tau : (n : ℕ) → Fin (bigN n) → Fin (bigN n) → ℝ)
    (tauJoint : (n : ℕ) → Fin (bigN n) → Fin (bigN n) → Fin (bigT n) → Fin (bigT n) → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (capGamma capPhi : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (Zcross Ztime : ℕ → Ω' → EuclideanSpace ℝ (Fin r)) : Prop where
  /-- The sizes grow simultaneously. -/
  path : IsSizePath bigN bigT
  /-- The factors have a finite fourth moment, which the source's `E‖F_t‖⁴ ≤ M` asserts and
  which, together with `e_memLp` below, makes the integrands of A, D and F integrable. Without it a
  Bochner integral of a non-integrable function is `0` and the bounds would hold vacuously. -/
  F_memLp : ∀ n t, MemLp (fun ω => F n ω t) 4 P
  /-- The errors have a finite eighth moment, which the source's `E|e_it|⁸ ≤ M` asserts. -/
  e_memLp : ∀ n i t, MemLp (fun ω => e n ω i t) 8 P
  /-- A: the fourth moment of the factors is bounded by `M`. -/
  A_moment : ∀ n t, ∫ ω, ‖F n ω t‖ ^ 4 ∂P ≤ M
  /-- A: the sample second moment of the factors converges in probability to `Σ_F`. -/
  A_limit : ∀ j k : Fin r, TendstoInMeasure P
    (fun n ω => (bigT n : ℝ)⁻¹ * ∑ t, F n ω t j * F n ω t k) atTop (fun _ => sigF j k)
  /-- A: the limit is positive definite. -/
  A_posDef : sigF.PosDef
  /-- B: the loadings are bounded. -/
  B_bound : ∀ n i, ‖lam n i‖ ≤ lamBar
  /-- B: the sample second moment of the loadings converges to `Σ_Λ`. -/
  B_limit : Tendsto
    (fun n => ‖(bigN n : ℝ)⁻¹ • ((loadingMatrix (lam n))ᵀ * loadingMatrix (lam n)) - sigLam‖)
    atTop (𝓝 0)
  /-- B: the limit is positive definite. -/
  B_posDef : sigLam.PosDef
  /-- C: the errors are centred. -/
  C_mean : ∀ n i t, ∫ ω, e n ω i t ∂P = 0
  /-- C: their eighth moments are bounded by `M`. -/
  C_moment : ∀ n i t, ∫ ω, |e n ω i t| ^ 8 ∂P ≤ M
  /-- C: `gamma` is the time correlation `γ_N(s, t) = E(N⁻¹ ∑_i e_is e_it)`. -/
  C_gamma : ∀ n s t, gamma n s t =
    ∫ ω, (bigN n : ℝ)⁻¹ * ∑ i, e n ω i s * e n ω i t ∂P
  /-- C: the diagonal time correlations are bounded by `M`. -/
  C_gamma_diag : ∀ n s, |gamma n s s| ≤ M
  /-- C: the averaged time correlations are bounded by `M`. -/
  C_gamma_sum : ∀ n, (bigT n : ℝ)⁻¹ * ∑ s, ∑ t, |gamma n s t| ≤ M
  /-- C: `tau` dominates the cross-section correlations `τ_ij,t = E(e_it e_jt)`. -/
  C_tau : ∀ n i j t, |∫ ω, e n ω i t * e n ω j t ∂P| ≤ |tau n i j|
  /-- C: the averaged cross-section correlations are bounded by `M`. -/
  C_tau_sum : ∀ n, (bigN n : ℝ)⁻¹ * ∑ i, ∑ j, |tau n i j| ≤ M
  /-- C: `tauJoint` is the joint correlation `τ_ij,ts = E(e_it e_js)`. -/
  C_tauJoint : ∀ n i j t s, tauJoint n i j t s = ∫ ω, e n ω i t * e n ω j s ∂P
  /-- C: the averaged joint correlations are bounded by `M`. -/
  C_tauJoint_sum : ∀ n, ((bigN n : ℝ) * (bigT n : ℝ))⁻¹ *
    ∑ i, ∑ j, ∑ t, ∑ s, |tauJoint n i j t s| ≤ M
  /-- C: the fourth moment of the centred cross-sectional sum scaled by `1/√N` is bounded by
  `M`. -/
  C_fourth : ∀ n s t, ∫ ω, |(bigN n : ℝ) ^ (-(1 : ℝ) / 2) *
    ∑ i, (e n ω i s * e n ω i t - ∫ ω', e n ω' i s * e n ω' i t ∂P)| ^ 4 ∂P ≤ M
  /-- D: the averaged squared factor-error cross moments are bounded by `M`. -/
  D_bound : ∀ n, ∫ ω, (bigN n : ℝ)⁻¹ *
    ∑ i, ‖(bigT n : ℝ) ^ (-(1 : ℝ) / 2) • ∑ t, e n ω i t • F n ω t‖ ^ 2 ∂P ≤ M
  /-- E: the time correlations are summable in `s`, uniformly in `t`. -/
  E_gamma : ∀ n t, ∑ s, |gamma n s t| ≤ M
  /-- E: the cross-section correlations are summable in `k`, uniformly in `i`. -/
  E_tau : ∀ n i, ∑ k, |tau n k i| ≤ M
  /-- F: the first bound of the source's Assumption F, for each `t`. -/
  F_bound₁ : ∀ n t, ∫ ω, ‖((bigN n : ℝ) * (bigT n : ℝ)) ^ (-(1 : ℝ) / 2) •
      ∑ s, ∑ k, (e n ω k s * e n ω k t - ∫ ω', e n ω' k s * e n ω' k t ∂P) • F n ω s‖ ^ 2 ∂P
    ≤ M
  /-- F: the second bound of the source's Assumption F, on the Frobenius norm of the `r × r`
  matrix `(N T)^{-1/2} ∑_t ∑_k F_t λ_kᵀ e_kt`. -/
  F_bound₂ : ∀ n, ∫ ω, ‖((bigN n : ℝ) * (bigT n : ℝ)) ^ (-(1 : ℝ) / 2) •
      ∑ t, ∑ k, e n ω k t •
        Matrix.vecMulVec (fun a => F n ω t a) (fun b => lam n k b)‖ ^ 2 ∂P ≤ M
  /-- F: `capGamma t` is the source's `Γ_t = lim_N N⁻¹ ∑_{i,j} λ_i λ_jᵀ E(e_it e_jt)`. -/
  capGamma_limit : ∀ tIdx : ℕ, Tendsto (fun n => (bigN n : ℝ)⁻¹ • ∑ i, ∑ j,
      (if h : tIdx < bigT n then ∫ ω, e n ω i ⟨tIdx, h⟩ * e n ω j ⟨tIdx, h⟩ ∂P else 0) •
        Matrix.vecMulVec (fun a => lam n i a) (fun b => lam n j b))
    atTop (𝓝 (capGamma tIdx))
  /-- F: `capPhi i` is the source's `Φ_i = plim_T T⁻¹ ∑_{s,t} E[F_t F_sᵀ e_is e_it]`. -/
  capPhi_limit : ∀ iIdx : ℕ, Tendsto (fun n => (bigT n : ℝ)⁻¹ • ∑ s, ∑ t,
      (if h : iIdx < bigN n then
        ∫ ω, (e n ω ⟨iIdx, h⟩ s * e n ω ⟨iIdx, h⟩ t) •
          Matrix.vecMulVec (fun a => F n ω t a) (fun b => F n ω s b) ∂P
      else 0))
    atTop (𝓝 (capPhi iIdx))
  /-- F: the limit variable of the cross-sectional central limit theorem at `t` is centred
  Gaussian with covariance `capGamma t`. -/
  Zcross_law : ∀ tIdx : ℕ, HasLaw (Zcross tIdx) (multivariateGaussian 0 (capGamma tIdx)) P'
  /-- F: for each `t`, `N^{-1/2} ∑_i λ_i e_it` converges in distribution to it. -/
  F_clt_cross : ∀ tIdx : ℕ, TendstoInDistribution
      (fun n ω => (bigN n : ℝ) ^ (-(1 : ℝ) / 2) •
        ∑ i, (if h : tIdx < bigT n then e n ω i ⟨tIdx, h⟩ else 0) • lam n i)
      atTop (Zcross tIdx) (fun _ => P) P'
  /-- F: the limit variable of the time-series central limit theorem at `i` is centred Gaussian
  with covariance `capPhi i`. -/
  Ztime_law : ∀ iIdx : ℕ, HasLaw (Ztime iIdx) (multivariateGaussian 0 (capPhi iIdx)) P'
  /-- F: for each `i`, `T^{-1/2} ∑_t F_t e_it` converges in distribution to it. -/
  F_clt_time : ∀ iIdx : ℕ, TendstoInDistribution
      (fun n ω => (bigT n : ℝ) ^ (-(1 : ℝ) / 2) •
        ∑ t, (if h : iIdx < bigN n then e n ω ⟨iIdx, h⟩ t else 0) • F n ω t)
      atTop (Ztime iIdx) (fun _ => P) P'
  /-- G: the eigenvalues of `Σ_Λ Σ_F` are distinct, as separability of its characteristic
  polynomial: no eigenvalue is repeated. The product of two positive definite matrices need not
  be symmetric, so this is stated on the characteristic polynomial rather than through a
  symmetric-matrix eigenvalue list. -/
  G_distinct : (sigLam * sigF).charpoly.Separable

end Domains.Economics.FactorModel
