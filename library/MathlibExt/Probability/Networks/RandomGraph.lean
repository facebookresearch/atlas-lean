/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Random graphs: exponential families and block models

Exponential-family random graph laws with full support on `SimpleGraph V`
for fixed finite `V`: normalized `PMF`, score and covariance derivatives,
identifiability iff. Stochastic block model: latent labelings,
admissible parameters giving a `PMF`, label swapping leaves the law
unchanged (Allman, Matias and Rhodes 2009, Section 2).

## References

* T. A. B. Snijders, *Markov chain Monte Carlo estimation of exponential random graph models*,
  Journal of Social Structure 3 (2002),
  <https://www.cmu.edu/joss/content/articles/volume3/Snijders.pdf>. Its sufficient statistic `u`
  and log-normalizer `ψ` are `t` and `Real.log (ergmNormalizer t θ)` here. Equation (3) is the
  exponential random graph law (`ergmProb`, `ergmLogLik`). Section 6 gives the moment equation
  `µ(θ) = u(y)` (eq. (24), `ergmScore_eq_zero_iff`), the mean as the gradient of `ψ`
  (eq. (25), `hasDerivAt_log_ergmNormalizer`, `hasDerivAt_log_ergmNormalizer_update`) and the
  covariance as the matrix of derivatives of the mean (eq. (26), `hasDerivAt_ergmMean`).
* E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables*, Annals of Statistics 37(6A) (2009), 3099–3132,
  <https://arxiv.org/abs/0809.5032>. Section 2 describes label swapping: relabeling the latent
  classes leaves the distribution of the observations unchanged.
-/

open scoped Matrix

namespace MathlibExt.Probability.Networks

@[expose] public section

/-- Normalizing constant `κ(θ)`, i.e. `e^ψ(θ)`. -/
noncomputable def ergmNormalizer {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) : ℝ :=
  ∑ G, Real.exp (θ ⬝ᵥ t G)

/-- The normalizer is strictly positive. -/
theorem ergmNormalizer_pos {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) : 0 < ergmNormalizer t θ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Exponential-family random graph law. -/
noncomputable def ergmProb {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (G : SimpleGraph V) : ℝ :=
  Real.exp (θ ⬝ᵥ t G) / ergmNormalizer t θ

/-- Each probability value is strictly positive. -/
theorem ergmProb_pos {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (G : SimpleGraph V) :
    0 < ergmProb t θ G := by
  unfold ergmProb
  exact div_pos (Real.exp_pos _) (ergmNormalizer_pos t θ)

/-- The probabilities sum to one. -/
theorem sum_ergmProb {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) : ∑ G, ergmProb t θ G = 1 := by
  simp only [ergmProb, ← Finset.sum_div]
  exact div_self (ergmNormalizer_pos t θ).ne'

/-- The law as a probability mass function. -/
noncomputable def ergmPMF {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) : PMF (SimpleGraph V) :=
  PMF.ofFintype (fun G => ENNReal.ofReal (ergmProb t θ G)) (by
    have hnn : ∀ G ∈ (Finset.univ : Finset (SimpleGraph V)),
      0 ≤ ergmProb t θ G :=
      fun G _ => le_of_lt (ergmProb_pos t θ G)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    rw [sum_ergmProb t θ]
    exact ENNReal.ofReal_one)

/-- Evaluation of the PMF version. -/
theorem ergmPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (G : SimpleGraph V) :
    ergmPMF t θ G = ENNReal.ofReal (ergmProb t θ G) := by
  rfl

/-- Real value of the PMF version. -/
theorem toReal_ergmPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (G : SimpleGraph V) :
    (ergmPMF t θ G).toReal = ergmProb t θ G := by
  rw [ergmPMF_apply]
  exact ENNReal.toReal_ofReal (le_of_lt (ergmProb_pos t θ G))

/-- Log-likelihood: the logarithm of the law in Snijders (2002), eq. (3). -/
noncomputable def ergmLogLik {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (y : SimpleGraph V) : ℝ :=
  θ ⬝ᵥ t y - Real.log (ergmNormalizer t θ)

/-- Log-likelihood equals the log probability. -/
theorem ergmLogLik_eq_log_ergmProb {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ)
    (y : SimpleGraph V) :
    ergmLogLik t θ y = Real.log (ergmProb t θ y) := by
  unfold ergmLogLik ergmProb
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (ergmNormalizer_pos t θ))]
  rw [Real.log_exp]

/-- Mean value `µ(θ)`. -/
noncomputable def ergmMean {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) : ι → ℝ :=
  fun k => ∑ G, ergmProb t θ G * t G k

/-- Observed minus expected; its zero set is the moment equation, Snijders (2002), eq. (24). -/
noncomputable def ergmScore {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (y : SimpleGraph V) : ι → ℝ :=
  t y - ergmMean t θ

/-- Moment equation: score vanishes iff observed equals expected. -/
theorem ergmScore_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (y : SimpleGraph V) :
    ergmScore t θ y = 0 ↔ t y = ergmMean t θ := by
  simp only [ergmScore, sub_eq_zero]

private theorem hasDerivAt_dot_line {ι : Type*} [Fintype ι]
    (θ v w : ι → ℝ) :
    HasDerivAt (fun s : ℝ => (θ + s • v) ⬝ᵥ w)
      (v ⬝ᵥ w) 0 := by
  simpa [add_dotProduct, smul_dotProduct] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (v ⬝ᵥ w)).const_add (θ ⬝ᵥ w)

private theorem hasDerivAt_exp_dot_line {ι : Type*} [Fintype ι]
    (θ v w : ι → ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp ((θ + s • v) ⬝ᵥ w))
      (Real.exp (θ ⬝ᵥ w) * (v ⬝ᵥ w)) 0 := by
  simpa using HasDerivAt.exp (hasDerivAt_dot_line θ v w)

private theorem hasDerivAt_normalizer_line {V : Type*}
    [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ v : ι → ℝ) :
    HasDerivAt (fun s : ℝ => ergmNormalizer t (θ + s • v))
      (∑ G, Real.exp (θ ⬝ᵥ t G) * (v ⬝ᵥ t G)) 0 :=
  HasDerivAt.fun_sum fun G _ => hasDerivAt_exp_dot_line θ v (t G)

private theorem dot_mean_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ v : ι → ℝ) :
    (v ⬝ᵥ ergmMean t θ) =
      ∑ G, ergmProb t θ G * (v ⬝ᵥ t G) := by
  simp only [ergmMean, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

private theorem dot_mean_eq_div {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ v : ι → ℝ) :
    (v ⬝ᵥ ergmMean t θ) =
      (∑ G, Real.exp (θ ⬝ᵥ t G) * (v ⬝ᵥ t G)) /
        ergmNormalizer t θ := by
  simp only [dot_mean_eq, ergmProb, div_mul_eq_mul_div, Finset.sum_div]

/-- The mean is the gradient of the log-normalizer `ψ = log κ`, Snijders (2002), eq. (25):
the derivative of `ψ` along `v` is `v ⬝ᵥ µ(θ)`. -/
theorem hasDerivAt_log_ergmNormalizer {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ v : ι → ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (ergmNormalizer t (θ + s • v)))
      (v ⬝ᵥ ergmMean t θ) 0 := by
  rw [dot_mean_eq_div]
  simpa using (hasDerivAt_normalizer_line t θ v).log (ergmNormalizer_pos t _).ne'

/-- Directional derivative of the log-likelihood is the score. -/
theorem hasDerivAt_ergmLogLik {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ)
    (y : SimpleGraph V) (v : ι → ℝ) :
    HasDerivAt (fun s : ℝ => ergmLogLik t (θ + s • v) y)
      (v ⬝ᵥ ergmScore t θ y) 0 := by
  unfold ergmLogLik ergmScore
  rw [dotProduct_sub]
  exact (hasDerivAt_dot_line θ v (t y)).sub (hasDerivAt_log_ergmNormalizer t θ v)

private theorem update_eq_add_single {ι : Type*} [DecidableEq ι]
    (θ : ι → ℝ) (k : ι) (s : ℝ) :
    Function.update θ k s =
      θ + (s - θ k) • Pi.single k 1 := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [h]

private theorem hasDerivAt_comp_update {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    {θ : ι → ℝ} {k : ι} {D : ℝ} (h : HasDerivAt (fun u : ℝ => F (θ + u • Pi.single k 1)) D 0) :
    HasDerivAt (fun s : ℝ => F (Function.update θ k s)) D (θ k) := by
  simp only [update_eq_add_single θ k]
  exact HasDerivAt.comp_sub_const (θ k) (θ k) (by rwa [sub_self])

/-- The mean is the gradient of the log-normalizer `ψ = log κ`, Snijders (2002), eq. (25):
`∂ψ/∂θ_k = µ_k(θ)`. -/
theorem hasDerivAt_log_ergmNormalizer_update {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ) [DecidableEq ι] (k : ι) :
    HasDerivAt
      (fun s : ℝ => Real.log (ergmNormalizer t (Function.update θ k s)))
      (ergmMean t θ k) (θ k) := by
  simpa using hasDerivAt_comp_update (F := fun θ => Real.log (ergmNormalizer t θ))
    (hasDerivAt_log_ergmNormalizer t θ (Pi.single k 1))

/-- Coordinate derivative of the log-likelihood is the score coordinate. -/
theorem hasDerivAt_ergmLogLik_update {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ)
    (y : SimpleGraph V) [DecidableEq ι] (k : ι) :
    HasDerivAt
      (fun s : ℝ => ergmLogLik t (Function.update θ k s) y)
      (ergmScore t θ y k) (θ k) := by
  simpa using hasDerivAt_comp_update (F := fun θ => ergmLogLik t θ y)
    (hasDerivAt_ergmLogLik t θ y (Pi.single k 1))

/-- Covariance matrix `Σ(θ)`. -/
noncomputable def ergmCov {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (t : SimpleGraph V → ι → ℝ)
    (θ : ι → ℝ) (j k : ι) : ℝ :=
  ∑ G, ergmProb t θ G * (t G j - ergmMean t θ j) *
    (t G k - ergmMean t θ k)

private theorem hasDerivAt_prob_line {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ v : ι → ℝ)
    (G : SimpleGraph V) :
    HasDerivAt (fun s : ℝ => ergmProb t (θ + s • v) G)
      (ergmProb t θ G *
        ((v ⬝ᵥ t G) - (v ⬝ᵥ ergmMean t θ))) 0 := by
  have hdiv := (hasDerivAt_exp_dot_line θ v (t G)).div (hasDerivAt_normalizer_line t θ v)
    (ergmNormalizer_pos t _).ne'
  have hne := (ergmNormalizer_pos t θ).ne'
  unfold ergmProb
  refine hdiv.congr_deriv ?_
  simp only [zero_smul, add_zero, dot_mean_eq_div]
  field_simp

private theorem sum_cov_mul_eq {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ v : ι → ℝ) (j : ι) :
    (∑ k, ergmCov t θ j k * v k) =
      ∑ G, ergmProb t θ G * (t G j - ergmMean t θ j) *
        ((v ⬝ᵥ t G) - (v ⬝ᵥ ergmMean t θ)) := by
  unfold ergmCov
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [← dotProduct_sub, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply]; ring

private theorem sum_prob_sub_zero {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ v : ι → ℝ) :
    ∑ G, ergmProb t θ G *
        ((v ⬝ᵥ t G) - (v ⬝ᵥ ergmMean t θ)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ergmProb, one_mul,
    ← dot_mean_eq, sub_self]

private theorem sum_mean_factor {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ) (j : ι)
    (v : ι → ℝ) :
    (∑ G, ergmProb t θ G *
        ((v ⬝ᵥ t G) - (v ⬝ᵥ ergmMean t θ)) * t G j) =
      ∑ G, ergmProb t θ G * (t G j - ergmMean t θ j) *
        ((v ⬝ᵥ t G) - (v ⬝ᵥ ergmMean t θ)) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_mul (ergmMean t θ j),
    ← sum_prob_sub_zero t θ v, Finset.sum_mul]
  exact Finset.sum_congr rfl fun G _ => by ring

/-- Derivative of the mean is the covariance, Snijders (2002), eq. (26). -/
theorem hasDerivAt_ergmMean {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ)
    (v : ι → ℝ) (j : ι) :
    HasDerivAt (fun s : ℝ => ergmMean t (θ + s • v) j)
      (∑ k, ergmCov t θ j k * v k) 0 := by
  rw [sum_cov_mul_eq, ← sum_mean_factor]
  exact HasDerivAt.fun_sum fun G _ => (hasDerivAt_prob_line t θ v G).mul_const (t G j)

/-- Derivative of the score; Hessian of log-likelihood is `-Σ(θ)`. -/
theorem hasDerivAt_ergmScore {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ)
    (y : SimpleGraph V) (v : ι → ℝ) (j : ι) :
    HasDerivAt (fun s : ℝ => ergmScore t (θ + s • v) y j)
      (-(∑ k, ergmCov t θ j k * v k)) 0 := by
  have hmean := hasDerivAt_ergmMean t θ v j
  have h := hmean.const_sub (t y j)
  simpa [ergmScore, Pi.sub_apply] using h

/-- A constant-statistic direction is irrelevant: if `v ⬝ᵥ t G = c` for every graph `G`, then
adding `v` to `θ` leaves the law unchanged. -/
theorem ergmProb_add_of_affine {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) (θ : ι → ℝ)
    {v : ι → ℝ} {c : ℝ} (h : ∀ G, v ⬝ᵥ t G = c) :
    ergmProb t (θ + v) = ergmProb t θ := by
  funext G
  unfold ergmProb ergmNormalizer
  simp only [add_dotProduct, h, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Identifiability iff no affine dependence. -/
theorem ergmProb_injective_iff {V : Type*} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι]
    (t : SimpleGraph V → ι → ℝ) :
    Function.Injective (ergmProb t) ↔
      ∀ (v : ι → ℝ) (c : ℝ),
        (∀ G, v ⬝ᵥ t G = c) → v = 0 := by
  constructor
  · intro hinj v c hc
    simpa using hinj (ergmProb_add_of_affine t 0 hc)
  · intro haff θ1 θ2 h12
    refine sub_eq_zero.mp (haff _ (Real.log (ergmNormalizer t θ1) -
      Real.log (ergmNormalizer t θ2)) fun G => ?_)
    have hG := congrArg Real.log (congrFun h12 G)
    rw [← ergmLogLik_eq_log_ergmProb, ← ergmLogLik_eq_log_ergmProb, ergmLogLik, ergmLogLik] at hG
    rw [sub_dotProduct]
    linarith

/-! ## Stochastic block model and label swapping

The graph weight below sums over latent labelings; permuting the class
labels leaves the weight unchanged (Allman, Matias and Rhodes 2009, Section 2).
Admissible parameters (positive mixing proportions summing to one,
symmetric affinities in `[0,1]`) make the weight a probability law,
exposed as a `PMF` with nonnegativity and normalization.
-/

/-- Admissible block-model parameters: positive `p` summing to one,
symmetric `W` in `[0,1]`. -/
def SBMAdmissible {K : Type*} [Fintype K] (p : K → ℝ)
    (W : K → K → ℝ) : Prop :=
  (∀ k, 0 < p k) ∧ (∑ k, p k = 1) ∧
    (∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) ∧ ∀ i j, W i j = W j i

/-- Prior weight of a labeling: each node draws its class independently. -/
noncomputable def sbmLabelWeight {V : Type*} [Fintype V]
    {K : Type*} [Fintype K] (p : K → ℝ) (z : V → K) : ℝ :=
  ∏ v, p (z v)

open Classical in
/-- Edge factor of a labeling: independent Bernoulli edges given classes. -/
noncomputable def sbmEdgeWeight {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] (W : K → K → ℝ) (z : V → K)
    (G : SimpleGraph V) : ℝ :=
  ∏ u, ∏ v, if u < v then
    (if G.Adj u v then W (z u) (z v) else 1 - W (z u) (z v)) else 1

/-- Block-model graph weight: sum over latent labelings.

This is an unnormalized weight for arbitrary `p` and `W`; under
`SBMAdmissible` it is a probability law (see `sbmGraphPMF`). -/
noncomputable def sbmGraphWeight {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] (p : K → ℝ) (W : K → K → ℝ)
    (G : SimpleGraph V) : ℝ :=
  ∑ z : V → K, sbmLabelWeight p z * sbmEdgeWeight W z G

/-- Relabeling the prior permutes the labeling. -/
theorem sbmLabelWeight_relabel {V : Type*} [Fintype V]
    {K : Type*} [Fintype K] {p : K → ℝ} {z : V → K}
    (σ : Equiv.Perm K) :
    sbmLabelWeight (p ∘ σ) z = sbmLabelWeight p (σ ∘ z) := by
  simp only [sbmLabelWeight, Function.comp_apply]

/-- Relabeling the affinities permutes the labeling. -/
theorem sbmEdgeWeight_relabel {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] {W : K → K → ℝ} {z : V → K}
    {G : SimpleGraph V} (σ : Equiv.Perm K) :
    sbmEdgeWeight (fun i j => W (σ i) (σ j)) z G
      = sbmEdgeWeight W (σ ∘ z) G := by
  simp only [sbmEdgeWeight, Function.comp_apply]

/-- Label swapping (Allman, Matias and Rhodes 2009, Section 2): relabeled parameters give the
same weight.

Parameters are identified at most modulo permutation of the classes: a
numerical clustering output is not statistical identification. Under
`SBMAdmissible` this is equality of laws (see `sbmGraphPMF_relabel`).
-/
theorem sbmGraphWeight_relabel {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] {p : K → ℝ} {W : K → K → ℝ}
    (σ : Equiv.Perm K) :
    sbmGraphWeight (V := V) (p ∘ σ) (fun i j => W (σ i) (σ j))
      = sbmGraphWeight p W := by
  funext G
  simp only [sbmGraphWeight, sbmLabelWeight_relabel σ,
    sbmEdgeWeight_relabel σ]
  exact Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl V) σ)
    (fun z => sbmLabelWeight p z * sbmEdgeWeight W z G)

/-- Admissibility is preserved under relabeling. -/
theorem SBMAdmissible_relabel {K : Type*} [Fintype K]
    {p : K → ℝ} {W : K → K → ℝ} (σ : Equiv.Perm K)
    (h : SBMAdmissible p W) :
    SBMAdmissible (p ∘ σ) (fun i j => W (σ i) (σ j)) := by
  obtain ⟨hpos, hsum, hmem, hsym⟩ := h
  exact ⟨fun k => hpos (σ k), (Equiv.sum_comp σ p).trans hsum, fun i j => hmem (σ i) (σ j),
    fun i j => hsym (σ i) (σ j)⟩

/-- The admissible parameter space is nonempty (uniform mixing). -/
theorem SBMAdmissible_nonempty {K : Type*} [Fintype K] [Nonempty K] :
    ∃ p : K → ℝ, ∃ W : K → K → ℝ, SBMAdmissible p W := by
  refine ⟨fun _ => 1 / Fintype.card K, fun _ _ => 1 / 2, fun k => ?_, by simp,
    fun i j => by norm_num, fun i j => rfl⟩
  exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)

private theorem sbmLabelWeight_pos {V : Type*} [Fintype V]
    {K : Type*} [Fintype K] {p : K → ℝ} {z : V → K}
    (hpos : ∀ k, 0 < p k) : 0 < sbmLabelWeight p z :=
  Finset.prod_pos fun v _ => hpos (z v)

private theorem sbmEdgeWeight_nonneg_aux {V : Type*} [Fintype V]
    [LinearOrder V] {K : Type*} [Fintype K] {W : K → K → ℝ}
    {z : V → K} {G : SimpleGraph V}
    (hmem : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) :
    0 ≤ sbmEdgeWeight W z G := by
  refine Finset.prod_nonneg fun u _ => Finset.prod_nonneg fun v _ => ?_
  have h := hmem (z u) (z v)
  split_ifs
  exacts [h.1, sub_nonneg.mpr h.2, zero_le_one]

/-- The graph weight is nonnegative under admissibility. -/
theorem sbmGraphWeight_nonneg {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] {p : K → ℝ} {W : K → K → ℝ}
    (G : SimpleGraph V) (h : SBMAdmissible p W) :
    0 ≤ sbmGraphWeight p W G := by
  obtain ⟨hpos, _, hmem, _⟩ := h
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (sbmLabelWeight_pos hpos).le (sbmEdgeWeight_nonneg_aux hmem)

private theorem sum_sbmLabelWeight_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {K : Type*} [Fintype K]
    {p : K → ℝ} (hsum : ∑ k, p k = 1) :
    ∑ z : V → K, sbmLabelWeight p z = 1 :=
  (Fintype.prod_sum (fun _ : V => p)).symm.trans (by simp [hsum])

/-- The unordered pairs of distinct vertices. -/
private noncomputable def sbmPairSet (V : Type*) [Fintype V] [LinearOrder V] :
    Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => p.1 < p.2)

private theorem sbmPairSet_mem {V : Type*} [Fintype V] [LinearOrder V] (u v : V)
    (h : u ≠ v) : (min u v, max u v) ∈ sbmPairSet V :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr h⟩

open Classical in
/-- Graphs correspond to boolean labelings of the unordered pairs. -/
private noncomputable def sbmGraphEquivBool (V : Type*) [Fintype V] [LinearOrder V]
    [DecidableEq V] : (↥(sbmPairSet V) → Bool) ≃ SimpleGraph V where
  toFun b :=
    { Adj := fun u v => if _h : u = v then False else
        b ⟨(min u v, max u v), sbmPairSet_mem u v _h⟩ = true
      symm := ⟨fun u v h => by simpa only [min_comm v u, max_comm v u, eq_comm (a := v)] using h⟩
      loopless := ⟨fun u h => by simp at h⟩ }
  invFun G p := decide (G.Adj p.1.1 p.1.2)
  left_inv := by
    intro b
    funext ⟨⟨u, v⟩, hp⟩
    have hp' : u < v := (Finset.mem_filter.mp hp).2
    simp [hp'.ne, min_eq_left hp'.le, max_eq_right hp'.le]
  right_inv := by
    intro G
    ext u v
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h.ne, min_eq_left h.le, max_eq_right h.le]
    · simp
    · simp [h.ne', min_eq_right h.le, max_eq_left h.le, G.adj_comm]

open Classical in
private theorem sbmEdgeWeight_eq_prod {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] {W : K → K → ℝ} {z : V → K}
    {G : SimpleGraph V} :
    sbmEdgeWeight W z G =
      ∏ p ∈ sbmPairSet V,
        (if G.Adj p.1 p.2 then W (z p.1) (z p.2) else
          1 - W (z p.1) (z p.2)) := by
  simp only [sbmEdgeWeight, sbmPairSet, Finset.prod_filter, Fintype.prod_prod_type]

open Classical in
private theorem sbmEdgeWeight_of_graphBool {V : Type*} [Fintype V] [LinearOrder V]
    [DecidableEq V] {K : Type*} [Fintype K] {W : K → K → ℝ} {z : V → K}
    (b : ↥(sbmPairSet V) → Bool) :
    sbmEdgeWeight W z (sbmGraphEquivBool V b) =
      ∏ p : ↥(sbmPairSet V),
        (if b p then W (z p.1.1) (z p.1.2) else
          1 - W (z p.1.1) (z p.1.2)) := by
  classical
  rw [sbmEdgeWeight_eq_prod, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
  have hcond : (sbmGraphEquivBool V b).Adj p.1.1 p.1.2 ↔ b p = true := by
    simp [sbmGraphEquivBool, hp.ne, min_eq_left hp.le, max_eq_right hp.le]
  simp only [hcond]

private theorem sum_sbmEdgeWeight_eq_one {V : Type*} [Fintype V]
    [LinearOrder V] [DecidableEq V] {K : Type*} [Fintype K]
    {W : K → K → ℝ} {z : V → K} :
    ∑ G : SimpleGraph V, sbmEdgeWeight W z G = 1 := by
  classical
  rw [← Equiv.sum_comp (sbmGraphEquivBool V)]
  simp only [sbmEdgeWeight_of_graphBool]
  exact (Fintype.prod_sum (fun (p : ↥(sbmPairSet V)) (c : Bool) =>
    if c then W (z p.1.1) (z p.1.2) else 1 - W (z p.1.1) (z p.1.2))).symm.trans (by simp)

/-- The graph weights sum to one under admissibility. -/
theorem sum_sbmGraphWeight {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K]
    {p : K → ℝ} {W : K → K → ℝ} (h : SBMAdmissible p W) :
    ∑ G : SimpleGraph V, sbmGraphWeight p W G = 1 := by
  obtain ⟨hpos, hsum, hmem, hsym⟩ := h
  unfold sbmGraphWeight
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_sbmEdgeWeight_eq_one, mul_one]
  exact sum_sbmLabelWeight_eq_one hsum

/-- Block-model graph law as a `PMF` under admissibility. -/
noncomputable def sbmGraphPMF {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (W : K → K → ℝ) (h : SBMAdmissible p W) :
    PMF (SimpleGraph V) :=
  PMF.ofFintype (fun G => ENNReal.ofReal (sbmGraphWeight p W G)) (by
    have hnn : ∀ G ∈ (Finset.univ : Finset (SimpleGraph V)),
      0 ≤ sbmGraphWeight p W G :=
      fun G _ => sbmGraphWeight_nonneg G h
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    rw [sum_sbmGraphWeight h]
    exact ENNReal.ofReal_one)

/-- Evaluation of the block-model `PMF`. -/
theorem sbmGraphPMF_apply {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] [DecidableEq K]
    {p : K → ℝ} {W : K → K → ℝ} {h : SBMAdmissible p W}
    (G : SimpleGraph V) :
    sbmGraphPMF p W h G = ENNReal.ofReal (sbmGraphWeight p W G) := by
  rfl

/-- Real value of the block-model `PMF`. -/
theorem toReal_sbmGraphPMF_apply {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] [DecidableEq K]
    {p : K → ℝ} {W : K → K → ℝ} {h : SBMAdmissible p W}
    (G : SimpleGraph V) :
    (sbmGraphPMF p W h G).toReal = sbmGraphWeight p W G := by
  rw [sbmGraphPMF_apply]
  exact ENNReal.toReal_ofReal (sbmGraphWeight_nonneg G h)

/-- Label swapping for the block-model `PMF`: relabeled admissible
parameters give the same law. -/
theorem sbmGraphPMF_relabel {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type*} [Fintype K] [DecidableEq K]
    {p : K → ℝ} {W : K → K → ℝ} (σ : Equiv.Perm K)
    (h : SBMAdmissible p W) :
    sbmGraphPMF (V := V) (p ∘ σ) (fun i j => W (σ i) (σ j))
      (SBMAdmissible_relabel σ h) = sbmGraphPMF (V := V) p W h := by
  apply PMF.ext
  intro G
  simp only [sbmGraphPMF_apply]
  rw [congrFun (sbmGraphWeight_relabel (V := V) σ) G]

/-- Label swapping makes the weight map non-injective. -/
theorem not_injective_sbmGraphWeight_of_relabel_ne {K : Type*}
    [Fintype K] {p : K → ℝ} {W : K → K → ℝ}
    (V : Type*) [Fintype V] [LinearOrder V] (σ : Equiv.Perm K)
    (h : (p ∘ σ, fun i j => W (σ i) (σ j)) ≠ (p, W)) :
    ¬ Function.Injective
      (fun θ : (K → ℝ) × (K → K → ℝ) =>
        sbmGraphWeight (V := V) θ.1 θ.2) := by
  intro hinj
  apply h
  refine hinj ?_
  exact sbmGraphWeight_relabel (V := V) (p := p) (W := W) σ

/-- Label swapping makes the admissible parameter-to-law map non-injective.

Identification holds at most modulo permutation of the latent classes.
-/
theorem not_injective_sbmGraphPMF_of_relabel_ne {K : Type*}
    [Fintype K] [DecidableEq K] {p : K → ℝ} {W : K → K → ℝ}
    (V : Type*) [Fintype V] [LinearOrder V]
    (σ : Equiv.Perm K) (h : SBMAdmissible p W)
    (hne : (p ∘ σ, fun i j => W (σ i) (σ j)) ≠ (p, W)) :
    ¬ Function.Injective
      (fun θ : {θ : (K → ℝ) × (K → K → ℝ) //
        SBMAdmissible θ.1 θ.2} =>
        sbmGraphPMF (V := V) θ.1.1 θ.1.2 θ.2) := by
  intro hinj
  apply hne
  exact congrArg Subtype.val (hinj (a₁ := ⟨(p ∘ σ, fun i j => W (σ i) (σ j)),
    SBMAdmissible_relabel σ h⟩) (a₂ := ⟨(p, W), h⟩) (sbmGraphPMF_relabel (V := V) σ h))

end

end MathlibExt.Probability.Networks
