/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.Statistics.HighDimensional.LassoBasicInequality
public import MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.Compact

/-!
# Lasso with penalty loadings and post-Lasso

For regressors $f_1, \dots, f_n \in \mathbb{R}^p$ and responses $d_1, \dots, d_n \in \mathbb{R}$,
with $p$ possibly much larger than $n$, Belloni, Chen, Chernozhukov and Hansen (§2.3) estimate a
sparse coefficient vector by Lasso with penalty loadings and by post-Lasso:

* `leastSquaresCriterion f d β`, the least-squares criterion
  $\hat Q(\beta) = E_n[(d_i - f_i'\beta)^2]$, where $E_n$ is the sample average;
* `lassoCriterion lam γ f d β`, the Lasso criterion
  $\hat Q(\beta) + \frac{\lambda}{n}\|\hat\Upsilon\beta\|_1$ with penalty level $\lambda$ and the
  diagonal matrix of penalty loadings
  $\hat\Upsilon = \operatorname{diag}(\gamma_1, \dots, \gamma_p)$;
* `lassoEstimators lam γ f d`, the Lasso estimators: the minimizers of the Lasso criterion over
  $\mathbb{R}^p$;
* `postLassoEstimators I f d`, the post-Lasso estimators on a set $I$ of coordinates: the
  minimizers of $\hat Q$ over the vectors supported in $I$. The source takes for $I$ a set that
  contains the support $\{j : \hat\beta_j \ne 0\}$ of a Lasso estimate $\hat\beta$, which is
  `Function.support`.

## Main results

* `lassoEstimators_nonempty`: for a penalty level $\lambda \ge 0$ and any loadings a Lasso
  estimator exists.
* `postLassoEstimators_nonempty`: on any set of coordinates a post-Lasso estimator exists.
* `lassoCriterion_one` and `isLassoEstimator_iff_mem_lassoEstimators`: with unit loadings the
  Lasso criterion is twice `LassoRestrictedEigenvalue.lassoObjective` with the penalty
  $\lambda/(2n)$, and for $n \ge 1$ its minimizers with $\lambda = 2n\tau$ and $\tau > 0$ are the
  Lasso estimators `IsLassoEstimator` with tuning parameter $\tau$.

## Implementation notes

The estimators are the sets of minimizers, so that an estimator in the source's sense is any
element of them. Both existence results come from one argument: each criterion is $h(L\beta)$ for a
linear map $L$ and a continuous function $h$ that grows at infinity, and $h$ attains its minimum on
the closed subspace $L(W)$, for $W$ the whole space or the vectors supported in $I$. With unit
loadings the Lasso criterion is twice the objective `LassoRestrictedEigenvalue.lassoObjective` with
the penalty $\lambda/(2n)$ (`lassoCriterion_one`), and for $n \ge 1$ a Lasso estimator with penalty
level $\lambda = 2n\tau$ and unit loadings is exactly a Lasso estimator `IsLassoEstimator` with the
tuning parameter $\tau > 0$ (`isLassoEstimator_iff_mem_lassoEstimators`).

## References

* [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
  instruments with an application to eminent domain*, arXiv:1010.4345v5
  (§2.3, pp. 10–11)][belloni2015optimalinstruments]
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace MathlibExt.Probability.Statistics.HighDimensional

variable {n p : ℕ}

/-- **Least-squares criterion.** For regressors $f_1, \dots, f_n \in \mathbb{R}^p$, responses
$d_1, \dots, d_n \in \mathbb{R}$ and $\beta \in \mathbb{R}^p$, the criterion
$\hat Q(\beta) = E_n[(d_i - f_i'\beta)^2] = \frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2$, where
$f_i'\beta = \sum_{j=1}^p f_{ij}\beta_j$; it is $0$ when $n = 0$.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§2.3,
p. 10)][belloni2015optimalinstruments]. -/
noncomputable def leastSquaresCriterion (f : Fin n → Fin p → ℝ) (d : Fin n → ℝ)
    (β : Fin p → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (d i - f i ⬝ᵥ β) ^ 2

/-- **Lasso criterion with penalty loadings.** For a penalty level $\lambda \in \mathbb{R}$, penalty
loadings $\gamma_1, \dots, \gamma_p \in \mathbb{R}$, regressors $f_1, \dots, f_n \in \mathbb{R}^p$,
responses $d_1, \dots, d_n \in \mathbb{R}$ and $\beta \in \mathbb{R}^p$, the criterion
$\hat Q(\beta) + \frac{\lambda}{n}\|\hat\Upsilon\beta\|_1$, where
$\hat Q(\beta) = \frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2$ with
$f_i'\beta = \sum_{j=1}^p f_{ij}\beta_j$,
$\hat\Upsilon = \operatorname{diag}(\gamma_1, \dots, \gamma_p)$ and
$\|\hat\Upsilon\beta\|_1 = \sum_{j=1}^p |\gamma_j\beta_j|$; it is $0$ when $n = 0$.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§2.3, (2.4),
p. 10)][belloni2015optimalinstruments]. -/
noncomputable def lassoCriterion (lam : ℝ) (γ : Fin p → ℝ) (f : Fin n → Fin p → ℝ)
    (d : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  leastSquaresCriterion f d β + lam / n * ∑ j, |(diagonal γ *ᵥ β) j|

/-- **Lasso estimators.** For a penalty level $\lambda \in \mathbb{R}$, penalty loadings
$\gamma_1, \dots, \gamma_p \in \mathbb{R}$, regressors $f_1, \dots, f_n \in \mathbb{R}^p$ and
responses $d_1, \dots, d_n \in \mathbb{R}$, the set
$\arg\min_{\beta \in \mathbb{R}^p} \hat Q(\beta) + \frac{\lambda}{n}\|\hat\Upsilon\beta\|_1$ of the
minimizers of the Lasso criterion, where $\hat Q(\beta) = \frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2$
with $f_i'\beta = \sum_{j=1}^p f_{ij}\beta_j$,
$\hat\Upsilon = \operatorname{diag}(\gamma_1, \dots, \gamma_p)$ and
$\|\hat\Upsilon\beta\|_1 = \sum_{j=1}^p |\gamma_j\beta_j|$ (the criterion is $0$ when $n = 0$).

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§2.3, (2.4),
p. 10)][belloni2015optimalinstruments]. -/
def lassoEstimators (lam : ℝ) (γ : Fin p → ℝ) (f : Fin n → Fin p → ℝ) (d : Fin n → ℝ) :
    Set (Fin p → ℝ) :=
  {β | ∀ β', lassoCriterion lam γ f d β ≤ lassoCriterion lam γ f d β'}

/-- **Post-Lasso estimators.** For a set $I \subseteq \{1, \dots, p\}$, regressors
$f_1, \dots, f_n \in \mathbb{R}^p$ and responses $d_1, \dots, d_n \in \mathbb{R}$, the set of the
minimizers of $\hat Q(\beta) = \frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2$, where
$f_i'\beta = \sum_{j=1}^p f_{ij}\beta_j$, over the vectors $\beta \in \mathbb{R}^p$ supported in
$I$, that is with $\beta_j = 0$ for every $j \notin I$ ($\hat Q$ is $0$ when $n = 0$).

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§2.3, (2.8),
p. 11)][belloni2015optimalinstruments], which takes for $I$ a set containing the support
$\{j : \hat\beta_j \ne 0\}$ of a Lasso estimate $\hat\beta$. -/
def postLassoEstimators (I : Set (Fin p)) (f : Fin n → Fin p → ℝ) (d : Fin n → ℝ) :
    Set (Fin p → ℝ) :=
  {β | Function.support β ⊆ I ∧
    ∀ β', Function.support β' ⊆ I → leastSquaresCriterion f d β ≤ leastSquaresCriterion f d β'}

/-- **With unit loadings the Lasso criterion is twice the Lagrangian Lasso objective.** For a
penalty level $\lambda \in \mathbb{R}$, regressors $f_1, \dots, f_n \in \mathbb{R}^p$, responses
$d_1, \dots, d_n \in \mathbb{R}$ and $\beta \in \mathbb{R}^p$, the Lasso criterion with unit penalty
loadings, $\frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2 + \frac{\lambda}{n}\sum_{j=1}^p |\beta_j|$ with
$f_i'\beta = \sum_{j=1}^p f_{ij}\beta_j$, is twice the objective
$\frac{1}{2n} \sum_{i=1}^n (d_i - f_i'\beta)^2 + \lambda' \sum_{j=1}^p |\beta_j|$ of
`LassoRestrictedEigenvalue.lassoObjective` for the matrix with rows $f_i$ and the penalty
$\lambda' = \lambda/(2n)$, where a division by $n$ or by $2n$ is read as $0$ when $n = 0$.

Source: derived here. -/
theorem lassoCriterion_one (lam : ℝ) (f : Fin n → Fin p → ℝ) (d : Fin n → ℝ) (β : Fin p → ℝ) :
    lassoCriterion lam 1 f d β =
      2 * LassoRestrictedEigenvalue.lassoObjective (Matrix.of f) d (lam / (2 * n)) β := by
  have hdiag : ∀ j, (diagonal (1 : Fin p → ℝ) *ᵥ β) j = β j := fun j => by simp
  simp only [lassoCriterion, leastSquaresCriterion, LassoRestrictedEigenvalue.lassoObjective,
    hdiag]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hrow : ∀ i, f i ⬝ᵥ β = (Matrix.of f *ᵥ β) i := fun i => rfl
    simp only [hrow]
    field_simp

/-- **Lasso with unit loadings is the Lasso with tuning parameter $\tau = \lambda/(2n)$.** For
$n \ge 1$ regressors $f_1, \dots, f_n \in \mathbb{R}^p$, responses $d_1, \dots, d_n \in \mathbb{R}$,
a real number $\tau$ and $\beta \in \mathbb{R}^p$, $\beta$ is a Lasso estimator with tuning
parameter $\tau$ in the sense of `IsLassoEstimator` ($\tau > 0$ and $\beta$ minimizes
$\frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2 + 2\tau \sum_{j=1}^p |\beta_j|$ over $\mathbb{R}^p$, where
$f_i'\beta = \sum_{j=1}^p f_{ij}\beta_j$) exactly when $\tau > 0$ and $\beta$ is a Lasso estimator
with penalty level $\lambda = 2n\tau$ and unit penalty loadings $\gamma_1 = \dots = \gamma_p = 1$.

Source: derived here. -/
theorem isLassoEstimator_iff_mem_lassoEstimators (hn : 0 < n) (f : Fin n → Fin p → ℝ)
    (d : Fin n → ℝ) (τ : ℝ) (β : Fin p → ℝ) :
    IsLassoEstimator (Matrix.of f) d τ β ↔ 0 < τ ∧ β ∈ lassoEstimators (2 * n * τ) 1 f d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ θ : Fin p → ℝ, lassoCriterion (2 * n * τ) 1 f d θ =
      1 / (n : ℝ) * sqL2norm (d - Matrix.of f *ᵥ θ) + 2 * τ * l1norm θ := by
    intro θ
    have hdiag : ∀ j, (diagonal (1 : Fin p → ℝ) *ᵥ θ) j = θ j := fun j => by simp
    have hrow : ∀ i, f i ⬝ᵥ θ = (Matrix.of f *ᵥ θ) i := fun i => rfl
    simp only [lassoCriterion, leastSquaresCriterion, sqL2norm, l1norm, hdiag, hrow,
      Pi.sub_apply]
    field_simp
  simp only [IsLassoEstimator, lassoEstimators, Set.mem_ofPred_eq, key]

/-! ### Existence of the estimators -/

/-- A continuous function on a finite-dimensional space that is at least its value at `0` off a
compact set attains its minimum over the image of a subspace under a linear map. -/
private theorem exists_forall_le_comp_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F)
    (W : Submodule ℝ E) {h : F → ℝ} (hh : Continuous h)
    (hc : ∀ᶠ y in cocompact F, h 0 ≤ h y) : ∃ β ∈ W, ∀ β' ∈ W, h (L β) ≤ h (L β') := by
  obtain ⟨v, hv, hmin⟩ := hh.continuousOn.exists_isMinOn'
    (s := ((W.map L : Submodule ℝ F) : Set F)) (Submodule.isClosed_of_finiteDimensional _)
    (Submodule.zero_mem _) (hc.filter_mono inf_le_left)
  obtain ⟨β, hβ, rfl⟩ := Submodule.mem_map.1 hv
  exact ⟨β, hβ, fun β' hβ' => hmin (Submodule.mem_map_of_mem hβ')⟩

/-- A fit `u` no worse than the zero fit has `‖u‖ ≤ 2 √(∑ i, d i ^ 2)`. -/
private theorem norm_le_of_sum_sq_sub_le {d u : Fin n → ℝ}
    (h : ∑ i, (d i - u i) ^ 2 ≤ ∑ i, d i ^ 2) : ‖u‖ ≤ 2 * √(∑ i, d i ^ 2) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : |d i - u i| ≤ √(∑ i, d i ^ 2) := Real.abs_le_sqrt
    ((single_le_sum (fun j _ => sq_nonneg (d j - u j)) (mem_univ i)).trans h)
  have h2 : |d i| ≤ √(∑ i, d i ^ 2) := Real.abs_le_sqrt
    (single_le_sum (fun j _ => sq_nonneg (d j)) (mem_univ i))
  rw [Real.norm_eq_abs]
  calc |u i| = |d i - (d i - u i)| := by ring_nf
    _ ≤ |d i| + |d i - u i| := abs_sub _ _
    _ ≤ 2 * √(∑ i, d i ^ 2) := by linarith

/-- **Lasso estimators exist.** For a penalty level $\lambda \ge 0$, penalty loadings
$\gamma_1, \dots, \gamma_p \in \mathbb{R}$, regressors $f_1, \dots, f_n \in \mathbb{R}^p$ and
responses $d_1, \dots, d_n \in \mathbb{R}$, the Lasso criterion
$\frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2 + \frac{\lambda}{n}\sum_{j=1}^p |\gamma_j\beta_j|$ has a
minimizer $\beta \in \mathbb{R}^p$ (the criterion is read as $0$ when $n = 0$).

Source: derived here. -/
theorem lassoEstimators_nonempty {lam : ℝ} (hlam : 0 ≤ lam) (γ : Fin p → ℝ)
    (f : Fin n → Fin p → ℝ) (d : Fin n → ℝ) : (lassoEstimators lam γ f d).Nonempty := by
  let L : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin p → ℝ) :=
    (Matrix.of f).mulVecLin.prod (lam • (diagonal γ).mulVecLin)
  let h : (Fin n → ℝ) × (Fin p → ℝ) → ℝ := fun y =>
    (n : ℝ)⁻¹ * ∑ i, (d i - y.1 i) ^ 2 + (n : ℝ)⁻¹ * ∑ j, |y.2 j|
  have hL : ∀ β, h (L β) = lassoCriterion lam γ f d β := by
    intro β
    have h1 : ∀ i, (L β).1 i = f i ⬝ᵥ β := fun i => rfl
    have h2 : ∀ j, (L β).2 j = lam * (diagonal γ *ᵥ β) j := fun j => rfl
    simp only [h, h1, h2, lassoCriterion, leastSquaresCriterion, abs_mul, abs_of_nonneg hlam,
      ← mul_sum]
    ring
  have hcont : Continuous h := by fun_prop
  have hc : ∀ᶠ y in cocompact ((Fin n → ℝ) × (Fin p → ℝ)), h 0 ≤ h y := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun y => by simp [h]
    set D := ∑ i, d i ^ 2 with hD
    have hD0 : 0 ≤ D := sum_nonneg fun i _ => sq_nonneg _
    filter_upwards [(isCompact_closedBall (0 : (Fin n → ℝ) × (Fin p → ℝ))
      (2 * √D + D)).compl_mem_cocompact] with y hy
    by_contra hlt
    replace hlt := not_le.1 hlt
    refine hy ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hA0 : 0 ≤ ∑ i, (d i - y.1 i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have hB0 : 0 ≤ ∑ j, |y.2 j| := sum_nonneg fun j _ => abs_nonneg _
    have key : ∑ i, (d i - y.1 i) ^ 2 + ∑ j, |y.2 j| < D := by
      have : (n : ℝ)⁻¹ * (∑ i, (d i - y.1 i) ^ 2 + ∑ j, |y.2 j|) < (n : ℝ)⁻¹ * D := by
        simpa [h, hD, mul_add] using hlt
      exact lt_of_mul_lt_mul_left this (inv_nonneg.2 hn'.le)
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor
    · exact (norm_le_of_sum_sq_sub_le (by linarith)).trans (le_add_of_nonneg_right hD0)
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs]
      have := single_le_sum (fun k _ => abs_nonneg (y.2 k)) (mem_univ j)
      have : 0 ≤ 2 * √D := by positivity
      linarith
  obtain ⟨β, -, hβ⟩ := exists_forall_le_comp_linearMap L ⊤ hcont hc
  exact ⟨β, fun β' => by simpa only [hL] using hβ β' Submodule.mem_top⟩

/-- **Post-Lasso estimators exist.** For a set $I \subseteq \{1, \dots, p\}$, regressors
$f_1, \dots, f_n \in \mathbb{R}^p$ and responses $d_1, \dots, d_n \in \mathbb{R}$, the criterion
$\frac1n \sum_{i=1}^n (d_i - f_i'\beta)^2$ has a minimizer over the vectors $\beta \in \mathbb{R}^p$
with $\beta_j = 0$ for every $j \notin I$ (the criterion is read as $0$ when $n = 0$).

Source: derived here. -/
theorem postLassoEstimators_nonempty (I : Set (Fin p)) (f : Fin n → Fin p → ℝ)
    (d : Fin n → ℝ) : (postLassoEstimators I f d).Nonempty := by
  let W : Submodule ℝ (Fin p → ℝ) := Submodule.pi Iᶜ fun _ => ⊥
  have hW : ∀ β : Fin p → ℝ, β ∈ W ↔ Function.support β ⊆ I := by
    intro β
    simp only [W, Submodule.mem_pi, Submodule.mem_bot, Set.mem_compl_iff,
      Function.support_subset_iff']
  let h : (Fin n → ℝ) → ℝ := fun u => (n : ℝ)⁻¹ * ∑ i, (d i - u i) ^ 2
  have hL : ∀ β, h ((Matrix.of f).mulVecLin β) = leastSquaresCriterion f d β := fun β => rfl
  have hcont : Continuous h := by fun_prop
  have hc : ∀ᶠ u in cocompact (Fin n → ℝ), h 0 ≤ h u := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun u => by simp [h]
    filter_upwards [(isCompact_closedBall (0 : Fin n → ℝ)
      (2 * √(∑ i, d i ^ 2))).compl_mem_cocompact] with u hu
    by_contra hlt
    replace hlt := not_le.1 hlt
    refine hu ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have key : ∑ i, (d i - u i) ^ 2 < ∑ i, d i ^ 2 := by
      have : (n : ℝ)⁻¹ * ∑ i, (d i - u i) ^ 2 < (n : ℝ)⁻¹ * ∑ i, d i ^ 2 := by
        simpa [h] using hlt
      exact lt_of_mul_lt_mul_left this (inv_nonneg.2 hn'.le)
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_sum_sq_sub_le key.le
  obtain ⟨β, hβW, hβ⟩ := exists_forall_le_comp_linearMap (Matrix.of f).mulVecLin W hcont hc
  exact ⟨β, (hW β).1 hβW, fun β' hβ' => by simpa only [hL] using hβ β' ((hW β').2 hβ')⟩

end MathlibExt.Probability.Statistics.HighDimensional
