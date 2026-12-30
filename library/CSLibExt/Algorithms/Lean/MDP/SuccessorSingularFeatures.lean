/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Probability.Statistics.PCA
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The best features for the values of rewards with identity second moments

For a Markov reward process with states $S = \{1, \dots, n\}$, a stochastic transition matrix $P$
and a discount $0 \le \gamma < 1$, the value of a reward $r$ is $\Psi r$, with the successor matrix
$\Psi = (I - \gamma P)^{-1}$. A representation with $k$ features is chosen before the reward is
known. This file shows which $k$ features approximate the values best, for the squared error
integrated over a measure on the rewards with identity second moments: the images by $\Psi$ of its
first $k$ right singular vectors (all of them, and zero columns, when $k$ is larger than the number
of states), with the error $\sum_{i > k} \sigma_i^2$. For a symmetric $P$, the eigenvectors of $P$
for its largest eigenvalues are as good, and $\sigma_i = 1/(1 - \gamma \lambda_i)$.

## Main results

* `successor_singular_features`: the successor matrix, the error of every set of features, the lower
  bound, the best features, and the symmetric case.

## Implementation notes

The successor matrix (`successorMatrix`) has the values of the unit rewards as columns. The value of
every reward is its product with the reward, by linearity of the value (`mrpValue_add`,
`mrpValue_smul`), and the successor matrix is a right inverse of $I - \gamma P$, by the Bellman
equation (`mrpValue_eq`). The error of a set of features is `featureError`, and `firstColumns` makes
a matrix of features from a family of vectors.

* For each reward, the infimum over the weights is $\|(I - \Pi)\Psi r\|^2$, where $\Pi$ is the
  orthogonal projection on the span of the features. Under identity second moments, its integral is
  $\sum_j \|(I - \Pi)\Psi e_j\|^2$; the coordinates are square-integrable because their squares have
  integral $1$. This is $\|\Psi - \Phi W_0\|_F^2$ for the matrix $\Phi W_0$ whose columns are the
  projections $\Pi \Psi e_j$, and it is at most $\|\Psi - \Phi W\|_F^2$ for every $W$. The rank of
  $\Phi W_0$ is at most $k$, so the Eckart–Young theorem
  (`Matrix.EckartYoungFrobenius.singularTailSq_le_frobSq_sub`) gives the lower bound.
* For the features $\Psi v_1, \dots, \Psi v_m$ with $m = \min(k, n)$, followed by $k - m$ zero
  columns, the truncation $\Psi \sum_{i \le m} v_i v_i^{\mathsf T}$ is of the form $\Phi W$. The
  error is therefore at most the squared Frobenius distance from the truncation to $\Psi$, namely
  $\sum_{i > k} \sigma_i^2$ (`Matrix.EckartYoungFrobenius.frobenius_sub_truncSVD_sq`).
* For a symmetric $P$, an eigenvector $e$ for $\lambda$ has $|\lambda| \le 1$ and $\Psi e = (1 -
  \gamma\lambda)^{-1} e$. The sum $\sum_j \|T u_j\|^2$ is the same for every orthonormal basis $u$,
  so in the eigenbasis the error is $\sum_j (1 - \gamma\lambda_j)^{-2} (1 - \|\Pi e_j\|^2)$, where
  $\sum_j \|\Pi e_j\|^2$ is the dimension of the span of the features, at most $k$. Since $(1 -
  \gamma\lambda_j)^{-2}$ is nonincreasing in $j$, the error is at least $\sum_{j > k} (1 -
  \gamma\lambda_j)^{-2}$, with equality for the first $m$ eigenvectors, followed by $k - m$ zero
  columns. So the tails of the two sequences $\sigma_i^2$ and $(1 - \gamma\lambda_i)^{-2}$ agree for
  every $k$, and the sequences are equal.

Indices start at $0$ in Lean and at $1$ in the docstrings.

## References

* M. G. Bellemare, W. Dabney, R. Dadashi, A. Ali Taïga, P. S. Castro, N. Le Roux, D. Schuurmans, T.
  Lattimore and C. Lyle, *A Geometric Perspective on Optimal Representations for Reinforcement
  Learning*, Advances in Neural Information Processing Systems 32 (2019) (not read; unverified)
* C. Eckart and G. Young, *The approximation of one matrix by another of lower rank*, Psychometrika
  1 (1936) (not read; unverified), for the bound used in items 1 and 2
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994
  (not read; unverified), for the value formula of a fixed policy
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SuccessorSingularFeatures

open Finset Matrix MeasureTheory Simplex
open scoped InnerProductSpace

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}

/-! ### The successor matrix -/

section Successor

variable (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-- **The successor matrix of a discounted Markov chain.** Let $S = \{1, \dots, n\}$ be a finite set
of states, $P$ a stochastic matrix on $S$ and $0 \le \gamma < 1$; the value $V_r$ of a reward $r : S
\to \mathbb{R}$ is the solution of $V = r + \gamma P V$. The successor matrix $\Psi$ is the $n
\times n$ matrix whose column $s'$ is the value of the reward that is $1$ at $s'$ and $0$ elsewhere.

Source: introduced here as notation. -/
noncomputable def successorMatrix : Matrix (Fin n) (Fin n) ℝ :=
  fun s s' => mrpValue P hP hγ0 hγ1 (Pi.single s' 1) s

-- The value as a linear map of the reward.
private noncomputable def valueMap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := mrpValue P hP hγ0 hγ1
  map_add' := mrpValue_add hP hγ0 hγ1
  map_smul' := mrpValue_smul hP hγ0 hγ1

-- The value of a reward `r` is `Ψ r`.
private theorem mrpValue_eq_mulVec (r : Fin n → ℝ) :
    mrpValue P hP hγ0 hγ1 r = successorMatrix hP hγ0 hγ1 *ᵥ r := by
  have hr : r = ∑ s', r s' • (Pi.single s' (1 : ℝ) : Fin n → ℝ) := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  change valueMap hP hγ0 hγ1 r = _
  conv_lhs => rw [hr, map_sum]
  funext s
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    successorMatrix]
  exact sum_congr rfl fun s' _ => mul_comm _ _

-- The successor matrix is `(I - γ P)⁻¹`.
private theorem successorMatrix_eq_inv :
    successorMatrix hP hγ0 hγ1 = (1 - γ • P)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  ext s s'
  have h := mrpValue_eq hP hγ0 hγ1 (Pi.single s' 1) s
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
    sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, successorMatrix]
  have hsum : ∑ x, γ * P s x * mrpValue P hP hγ0 hγ1 (Pi.single s' 1) x =
      γ * ∑ x, P s x * mrpValue P hP hγ0 hγ1 (Pi.single s' 1) x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hsum, h, add_sub_cancel_right]
  by_cases hs : s = s'
  · subst hs
    simp
  · simp [hs]

end Successor

/-! ### The error of a set of features -/

section Error

variable (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-- **The integrated error of a set of features for the values of random rewards.** Let $S = \{1,
\dots, n\}$ be a finite set of states, $P$ a stochastic matrix on $S$ and $0 \le \gamma < 1$; the
value $V_r$ of a reward $r : S \to \mathbb{R}$ is the solution of $V = r + \gamma P V$. For a
measure $\mu$ on the rewards and an $n \times k$ matrix $\Phi$ of features, $\mathcal{E}(\Phi) =
\int \inf_{w \in \mathbb{R}^k} \|V_r - \Phi w\|^2 \, d\mu(r)$, with the Euclidean norm; it is $0$
when the integrand is not integrable.

Source: introduced here. -/
noncomputable def featureError (μ : Measure (Fin n → ℝ)) {k : ℕ}
    (Φ : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∫ r, ⨅ w : Fin k → ℝ, ∑ s, (mrpValue P hP hγ0 hγ1 r s - (Φ *ᵥ w) s) ^ 2 ∂μ

/-- **A matrix of $k$ columns from a family of $n$ vectors.** For vectors $v_1, \dots, v_n$ of
$\mathbb{R}^n$ and a natural number $k$, the $n \times k$ matrix whose column $j$ is $v_j$ for $j
\le n$ and $0$ for $n < j \le k$.

Source: introduced here as notation. -/
def firstColumns (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  fun s j => if h : (j : ℕ) < n then v ⟨j, h⟩ s else 0

variable {k : ℕ}

-- The space spanned by the features.
private noncomputable def span (Φ : Matrix (Fin n) (Fin k) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (Matrix.toEuclideanLin Φ)

-- The column `j` of the successor matrix, `Ψ e_j`.
private noncomputable def col (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1) (EuclideanSpace.single j 1)

-- The error of the features in the Frobenius form: `∑ⱼ ‖(I - Π) Ψ e_j‖²`, with `Π` the orthogonal
-- projection on the span of the features.
private noncomputable def hsError (Φ : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ j, ‖col hP hγ0 hγ1 j - (span Φ).starProjection (col hP hγ0 hγ1 j)‖ ^ 2

-- The projection is at least as close as every point of the span.
private theorem norm_sub_proj_le (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [K.HasOrthogonalProjection] (v y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ K) :
    ‖v - K.starProjection v‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by
  have h : ‖v - K.starProjection v‖ ≤ ‖v - y‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩ (⟨y, hy⟩ : K)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

-- For each value, the best weights give the distance to the span.
private theorem iInf_eq (Φ : Matrix (Fin n) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⨅ w : Fin k → ℝ, ∑ s, (v s - (Φ *ᵥ w) s) ^ 2 =
      ‖v - (span Φ).starProjection v‖ ^ 2 := by
  have hw : ∀ w : Fin k → ℝ, ∑ s, (v s - (Φ *ᵥ w) s) ^ 2 =
      ‖v - Matrix.toEuclideanLin Φ (WithLp.toLp 2 w)‖ ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.toLpLin_apply]
  obtain ⟨x, hx⟩ : (span Φ).starProjection v ∈ span Φ := Submodule.starProjection_apply_mem _ v
  apply le_antisymm
  · refine (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩ x.ofLp).trans_eq ?_
    rw [hw, WithLp.toLp_ofLp, hx]
  · refine le_ciInf fun w => ?_
    rw [hw]
    exact norm_sub_proj_le _ v _ (LinearMap.mem_range_self _ _)

-- Under identity second moments, every coordinate is square-integrable.
private theorem memLp_coord {μ : Measure (Fin n → ℝ)}
    (hcov : ∀ i j, ∫ r, r i * r j ∂μ = if i = j then 1 else 0) (i : Fin n) :
    MemLp (fun r : Fin n → ℝ => r i) 2 μ := by
  have h : ∫ r, r i * r i ∂μ ≠ 0 := by rw [hcov, ite_eq_left rfl]; exact one_ne_zero
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  simpa [sq] using Integrable.of_integral_ne_zero h

-- Under identity second moments, `∫ ‖∑ⱼ rⱼ xⱼ‖² dμ = ∑ⱼ ‖xⱼ‖²`.
private theorem integral_norm_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Fin n → ℝ)} (hcov : ∀ i j, ∫ r, r i * r j ∂μ = if i = j then 1 else 0)
    (x : Fin n → E) :
    ∫ r, ‖∑ j, r j • x j‖ ^ 2 ∂μ = ∑ j, ‖x j‖ ^ 2 := by
  have hr := memLp_coord hcov
  have hexp : ∀ r : Fin n → ℝ, ‖∑ j, r j • x j‖ ^ 2 = ∑ j, ∑ l, r j * r l * ⟪x j, x l⟫_ℝ := by
    intro r
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hint : ∀ j l, Integrable (fun r : Fin n → ℝ => r j * r l * ⟪x j, x l⟫_ℝ) μ :=
    fun j l => ((hr j).integrable_mul (hr l)).mul_const _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint j l]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hint j l]
  simp_rw [integral_mul_const, hcov, ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (mem_univ _), real_inner_self_eq_norm_sq]

-- The error is the Frobenius form.
private theorem featureError_eq {μ : Measure (Fin n → ℝ)}
    (hcov : ∀ i j, ∫ r, r i * r j ∂μ = if i = j then 1 else 0) (Φ : Matrix (Fin n) (Fin k) ℝ) :
    featureError hP hγ0 hγ1 μ Φ = hsError hP hγ0 hγ1 Φ := by
  have hpt : ∀ r : Fin n → ℝ, ⨅ w : Fin k → ℝ, ∑ s, (mrpValue P hP hγ0 hγ1 r s - (Φ *ᵥ w) s) ^ 2 =
      ‖∑ j, r j • (col hP hγ0 hγ1 j - (span Φ).starProjection (col hP hγ0 hγ1 j))‖ ^ 2 := by
    intro r
    have hv : WithLp.toLp 2 (mrpValue P hP hγ0 hγ1 r) = ∑ j, r j • col hP hγ0 hγ1 j := by
      rw [mrpValue_eq_mulVec hP hγ0 hγ1]
      ext s
      simp [col, Matrix.toLpLin_apply, mulVec, dotProduct, mul_comm]
    have h := iInf_eq Φ (WithLp.toLp 2 (mrpValue P hP hγ0 hγ1 r))
    rw [h, hv, map_sum]
    simp only [map_smul, ← smul_sub, ← sum_sub_distrib]
  unfold featureError hsError
  simp_rw [hpt]
  exact integral_norm_sum_sq hcov _

end Error

/-! ### The best features: Eckart–Young -/

section EckartYoung

open scoped Matrix.Norms.Frobenius
open Matrix.EckartYoungFrobenius (frobSq frobSq_eq_norm_sq singularTailSq_eq_sum_Ico
  singularTailSq_le_frobSq_sub)

variable (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ}

-- The squared Frobenius distance from `Ψ` to `Φ W`, column by column.
private theorem frobSq_eq_cols (Φ : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin k) (Fin n) ℝ) :
    frobSq (successorMatrix hP hγ0 hγ1 - Φ * W) = ∑ j, ‖col hP hγ0 hγ1 j -
      Matrix.toEuclideanLin Φ (WithLp.toLp 2 (fun i => W i j))‖ ^ 2 := by
  unfold frobSq
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun s _ => ?_
  simp [col, Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]

-- Every `Φ W` is at least as far from `Ψ` as the projection.
private theorem hsError_le_frobSq (Φ : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin k) (Fin n) ℝ) :
    hsError hP hγ0 hγ1 Φ ≤ frobSq (successorMatrix hP hγ0 hγ1 - Φ * W) := by
  rw [frobSq_eq_cols]
  exact sum_le_sum fun j _ => norm_sub_proj_le _ _ _ (LinearMap.mem_range_self _ _)

-- The projection is some `Φ W₀`.
private theorem exists_frobSq_eq (Φ : Matrix (Fin n) (Fin k) ℝ) :
    ∃ W₀ : Matrix (Fin k) (Fin n) ℝ,
      frobSq (successorMatrix hP hγ0 hγ1 - Φ * W₀) = hsError hP hγ0 hγ1 Φ := by
  have h : ∀ j, ∃ x : EuclideanSpace ℝ (Fin k), Matrix.toEuclideanLin Φ x =
      (span Φ).starProjection (col hP hγ0 hγ1 j) := fun j =>
    Submodule.starProjection_apply_mem (span Φ) _
  choose x hx using h
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  rw [frobSq_eq_cols]
  refine sum_congr rfl fun j _ => ?_
  congr 3
  exact hx j

-- Item 1: the error is the best approximation of `Ψ` by `Φ W`, and Eckart–Young bounds it.
private theorem hsError_eq_iInf (Φ : Matrix (Fin n) (Fin k) ℝ) :
    hsError hP hγ0 hγ1 Φ =
      ⨅ W : Matrix (Fin k) (Fin n) ℝ, frobSq (successorMatrix hP hγ0 hγ1 - Φ * W) := by
  obtain ⟨W₀, hW₀⟩ := exists_frobSq_eq hP hγ0 hγ1 Φ
  have hb : BddBelow (Set.range fun W : Matrix (Fin k) (Fin n) ℝ =>
      frobSq (successorMatrix hP hγ0 hγ1 - Φ * W)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_antisymm
  · exact le_ciInf fun W => hsError_le_frobSq hP hγ0 hγ1 Φ W
  · rw [← hW₀]
    exact ciInf_le hb W₀

private theorem tail_le_hsError (Φ : Matrix (Fin n) (Fin k) ℝ) :
    ∑ i ∈ Ico k n, (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i ^ 2 ≤
      hsError hP hγ0 hγ1 Φ := by
  obtain ⟨W₀, hW₀⟩ := exists_frobSq_eq hP hγ0 hγ1 Φ
  rw [← hW₀, ← singularTailSq_eq_sum_Ico]
  exact singularTailSq_le_frobSq_sub _ _
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))

-- A sum over the first `min k n` indices, written over `Fin k` and over `Fin n`.
private theorem sum_fin_dite (g : Fin n → ℝ) :
    ∑ i : Fin k, (if h : (i : ℕ) < n then g ⟨i, h⟩ else 0) =
      ∑ i : Fin n with i.val < k, g i := by
  set F : ℕ → ℝ := fun i => if h : i < n then g ⟨i, h⟩ else 0 with hF
  have h1 : ∑ i : Fin k, (if h : (i : ℕ) < n then g ⟨i, h⟩ else 0) = ∑ i ∈ range k, F i :=
    Fin.sum_univ_eq_sum_range F k
  have h2 : ∑ i : Fin n with i.val < k, g i = ∑ i ∈ range n, if i < k then F i else 0 := by
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if i < k then F i else 0) n]
    refine sum_congr rfl fun i _ => ?_
    simp [hF, i.2]
  rw [h1, h2, ← sum_filter]
  have h3 : (range n).filter (· < k) = range (min k n) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h3]
  refine (sum_subset (range_subset_range.mpr (min_le_left k n)) fun i hik hnot => ?_).symm
  simp only [mem_range] at hik hnot
  have : ¬ i < n := by omega
  simp [hF, this]

-- The features of item 2: the images by `Ψ` of the first `k` right singular vectors.
private noncomputable def svdFeatures (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  firstColumns (fun i => Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)
    (Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix hP hγ0 hγ1) i)) k

-- The truncated singular value decomposition is `Φ W` for the features of item 2.
private theorem svdFeatures_mul :
    svdFeatures hP hγ0 hγ1 k * Matrix.of (fun (i : Fin k) (j : Fin n) => if h : i.val < n then
      Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix hP hγ0 hγ1) ⟨i, h⟩ j
        else 0) =
      Matrix.EckartYoungFrobenius.truncSVD (successorMatrix hP hγ0 hγ1) k := by
  set v := Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix hP hγ0 hγ1)
  ext s j
  rw [Matrix.EckartYoungFrobenius.truncSVD, Matrix.mul_sum, Matrix.sum_apply]
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_apply]
  rw [← sum_fin_dite, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [svdFeatures, firstColumns, Matrix.of_apply]
  split_ifs with h
  · simp [Matrix.toLpLin_apply, v]
  · simp

private theorem hsError_svdFeatures :
    hsError hP hγ0 hγ1 (svdFeatures hP hγ0 hγ1 k) =
      ∑ i ∈ Ico k n, (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i ^ 2 := by
  refine le_antisymm ?_ (tail_le_hsError hP hγ0 hγ1 _)
  refine (hsError_le_frobSq hP hγ0 hγ1 _ (Matrix.of (fun (i : Fin k) (j : Fin n) =>
    if h : i.val < n then
      Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix hP hγ0 hγ1) ⟨i, h⟩ j
        else 0))).trans_eq ?_
  rw [frobSq_eq_norm_sq, svdFeatures_mul]
  exact Matrix.EckartYoungFrobenius.frobenius_sub_truncSVD_sq _ k

end EckartYoung

/-! ### Symmetric transitions -/

section Symmetric

open MathlibExt.Probability.Statistics.PCA

variable {k : ℕ}

-- An eigenvalue of a row-stochastic matrix is at most `1` in absolute value.
private theorem abs_le_one_of_mulVec (hP : P ∈ rowStochastic ℝ (Fin n)) {v : Fin n → ℝ}
    (hv : v ≠ 0) {c : ℝ}
    (h : P *ᵥ v = c • v) : |c| ≤ 1 := by
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra hall
    exact hv (funext fun t => not_not.mp fun h => hall ⟨t, h⟩)
  have : Nonempty (Fin n) := ⟨t⟩
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => |v s|)
  have hvs : 0 < |v s| := lt_of_lt_of_le (abs_pos.mpr ht) (hs t)
  have h1 : |c| * |v s| ≤ |v s| := by
    have hcv : c * v s = ∑ t, P s t * v t := by
      have := congrFun h s
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at this
      exact this.symm
    rw [← abs_mul, hcv]
    calc |∑ t, P s t * v t| ≤ ∑ t, |P s t * v t| := abs_sum_le_sum_abs _ _
      _ = ∑ t, P s t * |v t| := sum_congr rfl fun t _ => by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
      _ ≤ ∑ t, P s t * |v s| := sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hs t) (nonneg_of_mem_rowStochastic hP)
      _ = |v s| := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
  nlinarith

private theorem one_sub_mul_pos (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {c : ℝ} (hc : |c| ≤ 1) :
    0 < 1 - γ * c := by
  have h1 : γ * c ≤ γ * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hγ0
  have h2 : γ * |c| ≤ γ := by nlinarith [abs_nonneg c]
  linarith

-- An eigenvector of `P` for `c` is an eigenvector of `Ψ` for `(1 - γ c)⁻¹`.
private theorem successorMatrix_mulVec (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {v : Fin n → ℝ} (hv : v ≠ 0) {c : ℝ}
    (h : P *ᵥ v = c • v) : successorMatrix hP hγ0 hγ1 *ᵥ v = (1 - γ * c)⁻¹ • v := by
  have hpos := one_sub_mul_pos hγ0 hγ1 (abs_le_one_of_mulVec hP hv h)
  rw [← mrpValue_eq_mulVec]
  symm
  refine eq_mrpValue hP hγ0 hγ1 fun s => ?_
  have hPv : ∑ s', P s s' * ((1 - γ * c)⁻¹ • v) s' = (1 - γ * c)⁻¹ * (c * v s) := by
    have := congrFun h s
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at this ⊢
    rw [← this, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [hPv]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

-- The ordered eigenvalues of a symmetric row-stochastic matrix are at most `1` in absolute value.
private theorem abs_orderedEigenvalues_le (hP : P ∈ rowStochastic ℝ (Fin n)) (hS : P.IsHermitian)
    (i : Fin n) :
    |orderedEigenvalues hS i| ≤ 1 := by
  refine abs_le_one_of_mulVec hP ?_ (mulVec_orderedEigenbasis hS i)
  intro h0
  have h1 := (orderedEigenbasis hS).orthonormal.1 i
  have : orderedEigenbasis hS i = 0 := by
    ext s
    exact congrFun h0 s
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

private theorem toEuclideanLin_orderedEigenbasis (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hS : P.IsHermitian) (i : Fin n) :
    Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1) (orderedEigenbasis hS i) =
      (1 - γ * orderedEigenvalues hS i)⁻¹ • orderedEigenbasis hS i := by
  have hv : ⇑(orderedEigenbasis hS i) ≠ 0 := by
    intro h0
    have h1 := (orderedEigenbasis hS).orthonormal.1 i
    have : orderedEigenbasis hS i = 0 := by
      ext s
      exact congrFun h0 s
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  have h := successorMatrix_mulVec hP hγ0 hγ1 hv (mulVec_orderedEigenbasis hS i)
  ext s
  simp [Matrix.toLpLin_apply, h]

-- The sum `∑ⱼ ‖T bⱼ‖²` does not depend on the orthonormal basis `b`.
private theorem sum_norm_sq_basis (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b b' : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ j, ‖T (b j)‖ ^ 2 = ∑ j, ‖T (b' j)‖ ^ 2 := by
  have ht (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
      (T.adjoint ∘ₗ T).trace ℝ _ = ∑ j, ‖T (v j)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ v]
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [← ht b, ← ht b']

-- The squared norms of the projections of an orthonormal basis add up to the dimension.
private theorem sum_norm_sq_proj (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ j, ‖K.starProjection (b j)‖ ^ 2 = Module.finrank ℝ K := by
  have hx : ∀ x, ‖K.starProjection x‖ ^ 2 = ⟪x, K.starProjection x⟫_ℝ := by
    intro x
    have h := Submodule.starProjection_inner_eq_zero x (K.starProjection x)
      (Submodule.starProjection_apply_mem K x)
    rw [inner_sub_left] at h
    rw [← real_inner_self_eq_norm_sq]
    linarith
  have hproj : LinearMap.IsProj K (K.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) :=
    ⟨fun x => Submodule.starProjection_apply_mem K x,
      fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  simp_rw [hx]
  rw [← hproj.trace, LinearMap.trace_eq_sum_inner _ b]
  rfl

-- `∑_{i ≥ k} aᵢ ≤ ∑ᵢ aᵢ (1 - cᵢ)` for nonincreasing nonnegative `a` and weights `0 ≤ cᵢ ≤ 1` of
-- total at most `k`.
private theorem tail_le_weighted {a c : Fin n → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hc : ∑ i, c i ≤ k) :
    ∑ i : Fin n with k ≤ i.val, a i ≤ ∑ i, a i * (1 - c i) := by
  by_cases hk : n ≤ k
  · rw [sum_eq_zero fun i hi => absurd (mem_filter.mp hi).2 (by have := i.2; omega)]
    exact sum_nonneg fun i _ => mul_nonneg (ha0 i) (by linarith [hc1 i])
  have hkn : k < n := Nat.lt_of_not_ge hk
  set t := a ⟨k, hkn⟩
  have hcount : ∑ i : Fin n, (if i.val < k then (1 : ℝ) else 0) = k := by
    rw [← sum_filter, ← sum_fin_dite (k := k) (fun _ => (1 : ℝ))]
    simp only [show ∀ i : Fin k, (i : ℕ) < n from fun i => by have := i.2; omega, dite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpt : ∀ i : Fin n, t * ((if i.val < k then 1 else 0) - c i) ≤
      a i * (1 - c i) - if k ≤ i.val then a i else 0 := by
    intro i
    by_cases h : i.val < k
    · have hti : t ≤ a i := ha (show i ≤ ⟨k, hkn⟩ from Fin.le_def.mpr h.le)
      rw [ite_eq_left h, ite_eq_right (by omega)]
      nlinarith [hc1 i]
    · have hti : a i ≤ t := ha (show (⟨k, hkn⟩ : Fin n) ≤ i from
        Fin.le_def.mpr (by simp only; omega))
      rw [ite_eq_right h, ite_eq_left (by omega)]
      nlinarith [hc0 i]
  have hs := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [← mul_sum, sum_sub_distrib, hcount, sum_sub_distrib, ← sum_filter] at hs
  have ht0 : 0 ≤ t := ha0 _
  nlinarith

variable (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The error as a sum over any orthonormal basis.
private theorem hsError_eq_basis (Φ : Matrix (Fin n) (Fin k) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    hsError hP hγ0 hγ1 Φ = ∑ j, ‖Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1) (b j) -
      (span Φ).starProjection (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1) (b j))‖ ^ 2 := by
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1) -
      ((span Φ).starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ∘ₗ
        Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1) with hT
  have h := sum_norm_sq_basis T (EuclideanSpace.basisFun (Fin n) ℝ) b
  simp only [hT, LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.basisFun_apply] at h
  exact h

-- In the eigenbasis of a symmetric `P`: `∑ⱼ (1 - γ λⱼ)⁻² (1 - ‖Π eⱼ‖²)`.
private theorem hsError_eig (hS : P.IsHermitian) (Φ : Matrix (Fin n) (Fin k) ℝ) :
    hsError hP hγ0 hγ1 Φ = ∑ j, ((1 - γ * orderedEigenvalues hS j)⁻¹) ^ 2 *
      (1 - ‖(span Φ).starProjection (orderedEigenbasis hS j)‖ ^ 2) := by
  rw [hsError_eq_basis hP hγ0 hγ1 Φ (orderedEigenbasis hS)]
  refine sum_congr rfl fun j _ => ?_
  rw [toEuclideanLin_orderedEigenbasis hP hγ0 hγ1 hS j, map_smul, ← smul_sub, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  set e := orderedEigenbasis hS j
  set p := (span Φ).starProjection e
  have h0 : ⟪p, e - p⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero e p (Submodule.starProjection_apply_mem _ e)
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (e - p) h0
  rw [add_sub_cancel, (orderedEigenbasis hS).orthonormal.1 j] at h1
  linarith

-- Item 3, the lower bound.
private theorem tailEig_le (hS : P.IsHermitian) (Φ : Matrix (Fin n) (Fin k) ℝ) :
    ∑ i : Fin n with k ≤ i.val, ((1 - γ * orderedEigenvalues hS i)⁻¹) ^ 2 ≤
      hsError hP hγ0 hγ1 Φ := by
  rw [hsError_eig hP hγ0 hγ1 hS Φ]
  refine tail_le_weighted (fun i j hij => ?_) (fun i => sq_nonneg _) (fun i => sq_nonneg _)
    (fun i => ?_) ?_
  · have hi := one_sub_mul_pos hγ0 hγ1 (abs_orderedEigenvalues_le hP hS i)
    have hj := one_sub_mul_pos hγ0 hγ1 (abs_orderedEigenvalues_le hP hS j)
    have hl := orderedEigenvalues_antitone hS hij
    have hle : 1 - γ * orderedEigenvalues hS i ≤ 1 - γ * orderedEigenvalues hS j := by
      nlinarith
    exact pow_le_pow_left₀ (inv_nonneg.mpr hj.le) (inv_anti₀ hi hle) 2
  · have h := (span Φ).norm_starProjection_apply_le (orderedEigenbasis hS i)
    rw [(orderedEigenbasis hS).orthonormal.1 i] at h
    nlinarith [norm_nonneg ((span Φ).starProjection (orderedEigenbasis hS i))]
  · rw [sum_norm_sq_proj]
    have h := LinearMap.finrank_range_le (Matrix.toEuclideanLin Φ)
    rw [finrank_euclideanSpace_fin] at h
    exact_mod_cast h

-- The features of item 3: the first `k` eigenvectors of `P`.
private noncomputable def eigFeatures (hS : P.IsHermitian) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  firstColumns (fun i => orderedEigenbasis hS i) k

private theorem toEuclideanLin_firstColumns (v : Fin n → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanLin (firstColumns v k) x =
      ∑ i : Fin k, x i • (if h : (i : ℕ) < n then v ⟨i, h⟩ else 0) := by
  ext s
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, firstColumns,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_comm]

private theorem hsError_eigFeatures (hS : P.IsHermitian) :
    hsError hP hγ0 hγ1 (eigFeatures hS k) =
      ∑ i : Fin n with k ≤ i.val, ((1 - γ * orderedEigenvalues hS i)⁻¹) ^ 2 := by
  rw [hsError_eig hP hγ0 hγ1 hS, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : k ≤ j.val
  · rw [ite_eq_left hj]
    have h0 : (span (eigFeatures hS k)).starProjection (orderedEigenbasis hS j) = 0 := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
        fun w hw => ?_
      obtain ⟨x, rfl⟩ := hw
      rw [sub_zero, eigFeatures, toEuclideanLin_firstColumns, inner_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [inner_smul_right]
      split_ifs with h
      · have hne : (⟨i, h⟩ : Fin n) ≠ j := fun he => by
          have := congrArg Fin.val he
          simp only at this
          have := i.2
          omega
        rw [(orderedEigenbasis hS).orthonormal.2 hne.symm, mul_zero]
      · rw [inner_zero_right, mul_zero]
    rw [h0, norm_zero]
    ring
  · rw [ite_eq_right hj]
    have hjk : j.val < k := Nat.lt_of_not_ge hj
    have hmem : orderedEigenbasis hS j ∈ span (eigFeatures hS k) := by
      refine ⟨EuclideanSpace.single ⟨j, hjk⟩ 1, ?_⟩
      rw [eigFeatures, toEuclideanLin_firstColumns, sum_eq_single ⟨j, hjk⟩]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, (orderedEigenbasis hS).orthonormal.1 j]
    ring

-- The two tails agree.
private theorem tails_eq (hS : P.IsHermitian) (k : ℕ) :
    ∑ i ∈ Ico k n, (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i ^ 2 =
      ∑ i : Fin n with k ≤ i.val, ((1 - γ * orderedEigenvalues hS i)⁻¹) ^ 2 := by
  apply le_antisymm
  · rw [← hsError_eigFeatures hP hγ0 hγ1 hS]
    exact tail_le_hsError hP hγ0 hγ1 _
  · rw [← hsError_svdFeatures hP hγ0 hγ1]
    exact tailEig_le hP hγ0 hγ1 hS _

private theorem sum_filter_le_succ (f : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n with i.val ≤ j.val, f j = f i + ∑ j : Fin n with i.val + 1 ≤ j.val, f j := by
  rw [sum_filter, sum_filter]
  have hpt : ∀ j : Fin n, (if i.val ≤ j.val then f j else 0) =
      (if j = i then f j else 0) + if i.val + 1 ≤ j.val then f j else 0 := by
    intro j
    by_cases h : j = i
    · subst h
      simp
    · have : j.val ≠ i.val := fun he => h (Fin.ext he)
      by_cases h2 : i.val ≤ j.val
      · rw [ite_eq_left h2, ite_eq_right h, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right h2, ite_eq_right h, ite_eq_right (by omega), add_zero]
  rw [sum_congr rfl fun j _ => hpt j, sum_add_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _)]

-- Item 3, the singular values.
private theorem singularValues_eq (hS : P.IsHermitian) (i : Fin n) :
    (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i =
      (1 - γ * orderedEigenvalues hS i)⁻¹ := by
  have h1 := tails_eq hP hγ0 hγ1 hS i
  have h2 := tails_eq hP hγ0 hγ1 hS (i + 1)
  rw [sum_eq_sum_Ico_succ_bot i.2, sum_filter_le_succ] at h1
  have hsq : (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i ^ 2 =
      ((1 - γ * orderedEigenvalues hS i)⁻¹) ^ 2 := by linarith
  have hpos := one_sub_mul_pos hγ0 hγ1 (abs_orderedEigenvalues_le hP hS i)
  exact (pow_left_inj₀ (LinearMap.singularValues_nonneg _ _) (inv_nonneg.mpr hpos.le)
    two_ne_zero).mp hsq

end Symmetric

/-! ### The theorem -/

open MathlibExt.Probability.Statistics.PCA in
/-- **For a finite Markov reward process with discount $0 \le \gamma < 1$ and identity reward second
moments, the successor matrix maps its leading right singular vectors to optimal features, with zero
padding if needed.** Let $S = \{1, \dots, n\}$ be a finite set of states, $P$ a stochastic matrix on
$S$, with $P(s, s') \ge 0$ and $\sum_{s'} P(s, s') = 1$, and $0 \le \gamma < 1$. For a reward $r : S
\to \mathbb{R}$, the value $V_r$, the expected discounted sum of the rewards, is the solution of
$V = r + \gamma P V$. The successor matrix $\Psi$ is the matrix whose column $s'$ is the value of
the reward that is $1$ at $s'$ and $0$ elsewhere; let $\sigma_1 \ge \sigma_2 \ge \dots \ge \sigma_n$
be its singular values and $v_1, \dots, v_n$ orthonormal eigenvectors of $\Psi^{\mathsf T} \Psi$ for
$\sigma_1^2, \dots, \sigma_n^2$, its right singular vectors. Let $\mu$ be a measure on the rewards
(for instance the law of a random reward) with identity second moments: $\int r(s)\, r(s')\,
d\mu(r) = 1$ if $s = s'$ and $0$ otherwise. A set of $k$ features is an $n \times k$ matrix $\Phi$,
and its error is the integrated squared error of the best approximation of the value by combinations
of the features, $$\mathcal{E}(\Phi) = \int \inf_{w \in \mathbb{R}^k} \|V_r - \Phi w\|^2 \,
d\mu(r),$$ with the Euclidean norm. Then $\Psi = (I - \gamma P)^{-1}$ and $V_r = \Psi r$ for every
reward $r$, and, for every $k \ge 0$:

1. for every $\Phi$, $\mathcal{E}(\Phi)$ is the infimum of $\|\Psi - \Phi W\|_F^2$ over the
   $k \times n$ matrices $W$, where $\|\cdot\|_F^2$ is the sum of the squared entries, and
   $\mathcal{E}(\Phi) \ge \sum_{i > k} \sigma_i^2$;
2. equality holds for the features $\Psi v_1, \dots, \Psi v_m$, with $m = \min(k, n)$, followed by
   $k - m$ zero columns;
3. if $P$ is symmetric, with eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$ and orthonormal
   eigenvectors $e_1, \dots, e_n$, then $\sigma_i = 1/(1 - \gamma \lambda_i)$ for every $i$, every
   $\Phi$ has $\mathcal{E}(\Phi) \ge \sum_{i > k} (1 - \gamma \lambda_i)^{-2}$, and equality holds
   for the features $e_1, \dots, e_m$, with $m = \min(k, n)$, followed by $k - m$ zero columns.

Source: the identity $V_r = (I - \gamma P)^{-1}r$ is the value formula of a fixed policy, see M. L.
Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994 (not
read; unverified). M. G. Bellemare, W. Dabney, R. Dadashi, A. Ali Taïga, P. S. Castro, N. Le Roux,
D. Schuurmans, T. Lattimore and C. Lyle, *A Geometric Perspective on Optimal Representations for
Reinforcement Learning*, Advances in Neural Information Processing Systems 32 (2019) (not read;
unverified), study optimal representations for value functions. Items 1 and 2 use the bound of C.
Eckart and G. Young, *The approximation of one matrix by another of lower rank*, Psychometrika 1,
1936 (not read; unverified), and its attainment by truncation. Derived here: the reduction for
measures with identity second moments and the symmetric specialization. -/
theorem successor_singular_features (hP : P ∈ rowStochastic ℝ (Fin n)) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {μ : Measure (Fin n → ℝ)}
    (hcov : ∀ i j, ∫ r, r i * r j ∂μ = if i = j then 1 else 0) (k : ℕ) :
    (successorMatrix hP hγ0 hγ1 = (1 - γ • P)⁻¹ ∧
      ∀ r, mrpValue P hP hγ0 hγ1 r = successorMatrix hP hγ0 hγ1 *ᵥ r) ∧
    (∀ Φ : Matrix (Fin n) (Fin k) ℝ,
      featureError hP hγ0 hγ1 μ Φ = ⨅ W : Matrix (Fin k) (Fin n) ℝ,
        Matrix.EckartYoungFrobenius.frobSq (successorMatrix hP hγ0 hγ1 - Φ * W) ∧
      ∑ i ∈ Ico k n, (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i ^ 2 ≤
        featureError hP hγ0 hγ1 μ Φ) ∧
    featureError hP hγ0 hγ1 μ (firstColumns (fun i => Matrix.toEuclideanLin
        (successorMatrix hP hγ0 hγ1)
        (Matrix.EckartYoungFrobenius.rightSingularBasis (successorMatrix hP hγ0 hγ1) i)) k) =
      ∑ i ∈ Ico k n, (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i ^ 2 ∧
    ∀ hS : P.IsHermitian,
      (∀ Φ : Matrix (Fin n) (Fin k) ℝ,
        ∑ i : Fin n with k ≤ i.val, ((1 - γ * orderedEigenvalues hS i)⁻¹) ^ 2 ≤
          featureError hP hγ0 hγ1 μ Φ) ∧
      featureError hP hγ0 hγ1 μ (firstColumns (fun i => orderedEigenbasis hS i) k) =
        ∑ i : Fin n with k ≤ i.val, ((1 - γ * orderedEigenvalues hS i)⁻¹) ^ 2 ∧
      ∀ i : Fin n, (Matrix.toEuclideanLin (successorMatrix hP hγ0 hγ1)).singularValues i =
        (1 - γ * orderedEigenvalues hS i)⁻¹ := by
  simp only [featureError_eq hP hγ0 hγ1 hcov]
  refine ⟨⟨successorMatrix_eq_inv hP hγ0 hγ1, mrpValue_eq_mulVec hP hγ0 hγ1⟩,
    fun Φ => ⟨hsError_eq_iInf hP hγ0 hγ1 Φ, tail_le_hsError hP hγ0 hγ1 Φ⟩,
    hsError_svdFeatures hP hγ0 hγ1, fun hS => ⟨fun Φ => tailEig_le hP hγ0 hγ1 hS Φ,
      hsError_eigFeatures hP hγ0 hγ1 hS, singularValues_eq hP hγ0 hγ1 hS⟩⟩

end Cslib.Algorithms.Lean.MarkovDecision.SuccessorSingularFeatures
