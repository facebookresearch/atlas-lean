/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.FisherInformation
public import MathlibExt.Probability.Statistics.PoissonLikelihood
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The point-process likelihood and the information lost by binning

Let `μ` be a measure on a measurable space `α` (Lebesgue measure on a domain `Ω ⊆ ℝᵈ` in the
source) and let `u θ : α → ℝ` be the intensity of a Poisson point process for each parameter `θ`.

* `pointProcessLikelihood μ u θ x`: the likelihood `(∏ i, u θ (x i)) * exp (-∫ u θ ∂μ)` of a finite
  configuration of points `x`.
* `binnedLikelihood μ u A θ n`: the likelihood of the counts `n` of the sets `A k` under
  independent Poisson laws of means `∫_{A k} u θ ∂μ`, a product of main's Poisson likelihoods
  `MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik`.
* `binnedInformation μ u A θ`: for a real parameter, the binned information
  `∑ k, (∫_{A k} ∂_θ u)² / ∫_{A k} u θ`, the information of these counts for a partition.
* `binnedInformation_le_fisherInformation`: if `u t x ≥ 0` for all `t` and `x` and
  `(∂_θ u)² / u θ` is integrable, then for every finite measurable partition `A` the binned
  information is at most `fisherInformation μ u θ = ∫ (∂_θ u)² / u θ ∂μ`, the information of the
  point-process likelihood.
* `binnedLikelihood_eq_of_injective`: when each bin holds at most one point of `x`, the binned
  likelihood of the counts of `x` is `exp (-∫ u θ ∂μ) * ∏ i, ∫_{A (b i)} u θ ∂μ`, where `b i` is
  the bin of `x i`.

## References

* [C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, *Inferring stochastic rates from
  heterogeneous snapshots of particle positions* (§2.3, §3.1, §4.3, §4.4)][miles2023snapshots]
-/

namespace MathlibExt.Probability.Statistics.PointProcessLikelihood

open Function MeasureTheory
open MathlibExt.Probability.Statistics.FisherInformation (fisherInformation)
open MathlibExt.Probability.Statistics.PoissonLikelihood (poissonLik)

variable {α Θ : Type*} [MeasurableSpace α]

public section

/-- **Point-process likelihood.** Let $\mu$ be a measure on a measurable space $\alpha$, and for
each parameter $\theta$ let $u(\cdot\,;\theta)$ be a real function on $\alpha$, the intensity of a
Poisson point process. For a configuration $x = (x_1, \dots, x_n)$ of points of $\alpha$, the
point-process likelihood is
$$L(\theta; x) = \Big(\prod_{i=1}^{n} u(x_i;\theta)\Big)
  \exp\Big(-\int u(y;\theta)\, d\mu(y)\Big).$$
Here the integral is taken as $0$ when $u(\cdot\,;\theta)$ is not integrable. In the source, $\mu$
is Lebesgue measure on a domain $\Omega \subseteq \mathbb{R}^d$.

Source: [C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, *Inferring stochastic rates from
heterogeneous snapshots of particle positions* (§2.3, Definition 2.3, (8),
p. 9)][miles2023snapshots]. -/
noncomputable def pointProcessLikelihood (μ : Measure α) (u : Θ → α → ℝ) (θ : Θ) {n : ℕ}
    (x : Fin n → α) : ℝ :=
  (∏ i, u θ (x i)) * Real.exp (-∫ y, u θ y ∂μ)

-- Unfolds `pointProcessLikelihood`.
theorem pointProcessLikelihood_def (μ : Measure α) (u : Θ → α → ℝ) (θ : Θ) {n : ℕ}
    (x : Fin n → α) :
    pointProcessLikelihood μ u θ x = (∏ i, u θ (x i)) * Real.exp (-∫ y, u θ y ∂μ) := by
  rw [pointProcessLikelihood]

/-- **Likelihood of binned Poisson counts.** Let $\mu$ be a measure on a measurable space $\alpha$,
and for each parameter $\theta$ let $u(\cdot\,;\theta)$ be a real function on $\alpha$. For sets
$A_1, \dots, A_K$ of $\alpha$ and counts $n_1, \dots, n_K$, the likelihood of the counts under
independent Poisson laws of means $m_k(\theta) = \int_{A_k} u(y;\theta)\, d\mu(y)$ is the product
of their Poisson likelihoods (`MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik`)
$$\prod_{k=1}^{K} e^{-m_k(\theta)}\, \frac{m_k(\theta)^{n_k}}{n_k!},$$
where $m_k(\theta)$ is taken as $0$ when $u(\cdot\,;\theta)$ is not integrable on $A_k$. In the
source, $\mu$ is Lebesgue measure on a domain $\Omega \subseteq \mathbb{R}^d$.

Source: [C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, *Inferring stochastic rates from
heterogeneous snapshots of particle positions* (§2.3, (7), p. 8)][miles2023snapshots]. -/
noncomputable def binnedLikelihood (μ : Measure α) (u : Θ → α → ℝ) {K : ℕ} (A : Fin K → Set α)
    (θ : Θ) (n : Fin K → ℕ) : ℝ :=
  ∏ k, poissonLik (∫ y in A k, u θ y ∂μ) (n k)

-- Unfolds `binnedLikelihood`.
theorem binnedLikelihood_def (μ : Measure α) (u : Θ → α → ℝ) {K : ℕ} (A : Fin K → Set α)
    (θ : Θ) (n : Fin K → ℕ) :
    binnedLikelihood μ u A θ n = ∏ k, poissonLik (∫ y in A k, u θ y ∂μ) (n k) := by
  rw [binnedLikelihood]

/-- **Binned information.** Let $\mu$ be a measure on a measurable space $\alpha$, and for each
real parameter $t$ let $u(\cdot\,;t)$ be a real function on $\alpha$; write
$\partial_\theta u(x;\theta)$ for the derivative of $t \mapsto u(x;t)$ at $\theta$. For sets
$A_1, \dots, A_K$ of $\alpha$, the binned information is
$$I_{\mathrm{bin}}(\theta) = \sum_{k=1}^{K}
  \frac{\big(\int_{A_k} \partial_\theta u(x;\theta)\, d\mu(x)\big)^2}
    {\int_{A_k} u(x;\theta)\, d\mu(x)},$$
where an integral of a function that is not integrable on $A_k$ is taken as $0$, and a set with
$\int_{A_k} u(x;\theta)\, d\mu(x) = 0$ contributes $0$. For $u \ge 0$ and pairwise disjoint sets
$A_k$ on which $u(\cdot\,;\theta)$ is integrable, with
$\partial_\theta \int_{A_k} u\, d\mu = \int_{A_k} \partial_\theta u\, d\mu$, it is the information
of the counts of the sets $A_k$, independent Poisson variables of means
$\int_{A_k} u(x;\theta)\, d\mu(x)$. In the source, $\mu$ is Lebesgue measure on a domain
$\Omega \subseteq \mathbb{R}^d$ and the sets $A_k$ partition it.

Source: [C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, *Inferring stochastic rates from
heterogeneous snapshots of particle positions* (§4.4, proof of Proposition 4.3, (41),
p. 22)][miles2023snapshots]. -/
noncomputable def binnedInformation (μ : Measure α) (u : ℝ → α → ℝ) {K : ℕ}
    (A : Fin K → Set α) (θ : ℝ) : ℝ :=
  ∑ k, (∫ x in A k, deriv (fun t => u t x) θ ∂μ) ^ 2 / ∫ x in A k, u θ x ∂μ

-- Unfolds `binnedInformation`.
theorem binnedInformation_def (μ : Measure α) (u : ℝ → α → ℝ) {K : ℕ} (A : Fin K → Set α)
    (θ : ℝ) :
    binnedInformation μ u A θ =
      ∑ k, (∫ x in A k, deriv (fun t => u t x) θ ∂μ) ^ 2 / ∫ x in A k, u θ x ∂μ := by
  rw [binnedInformation]

end

-- One bin: `(∫_A w)² / ∫_A v ≤ ∫_A w² / v` when `v ≥ 0` and `w` vanishes where `v` does. For
-- `m = ∫_A v > 0` and `c = ∫_A w`, it is `0 ≤ ∫_A (w - (c / m) v)² / v = ∫_A w² / v - c² / m`.
private theorem sq_setIntegral_div_le {μ : Measure α} {v w : α → ℝ} {A : Set α}
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, v x = 0 → w x = 0)
    (hq : IntegrableOn (fun x => w x ^ 2 / v x) A μ) :
    (∫ x in A, w x ∂μ) ^ 2 / (∫ x in A, v x ∂μ) ≤ ∫ x in A, w x ^ 2 / v x ∂μ := by
  have hR : 0 ≤ ∫ x in A, w x ^ 2 / v x ∂μ :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (hv x)
  by_cases hvi : IntegrableOn v A μ
  swap
  · rw [integral_undef hvi, div_zero]
    exact hR
  by_cases hwi : IntegrableOn w A μ
  swap
  · rw [integral_undef hwi]
    simpa using hR
  set m := ∫ x in A, v x ∂μ with hm_def
  set c := ∫ x in A, w x ∂μ with hc_def
  have hm : 0 ≤ m := integral_nonneg fun x => hv x
  rcases hm.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hR
  set l := c / m
  have key : ∀ x, (w x - l * v x) ^ 2 / v x = w x ^ 2 / v x - 2 * l * w x + l ^ 2 * v x := by
    intro x
    by_cases h : v x = 0
    · simp [h, hw x h]
    · field_simp
      ring
  have hnn : 0 ≤ ∫ x in A, (w x - l * v x) ^ 2 / v x ∂μ :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (hv x)
  simp_rw [key] at hnn
  have h1 : IntegrableOn (fun x => w x ^ 2 / v x - 2 * l * w x) A μ := hq.sub (hwi.const_mul _)
  have h2 : IntegrableOn (fun x => l ^ 2 * v x) A μ := hvi.const_mul _
  have h3 : IntegrableOn (fun x => 2 * l * w x) A μ := hwi.const_mul _
  rw [integral_add h1 h2, integral_sub hq h3, integral_const_mul, integral_const_mul, ← hc_def,
    ← hm_def] at hnn
  have e : c ^ 2 / m = 2 * l * c - l ^ 2 * m := by
    simp only [l]
    field_simp
    ring
  linarith

/-- **Point-process likelihood dominates binned likelihoods.** Let $\mu$ be a measure on a
measurable space $\alpha$ and let $u(x;t) \ge 0$ for all $x \in \alpha$ and all real $t$; write
$\partial_\theta u(x;\theta)$ for the derivative of $t \mapsto u(x;t)$ at $\theta$. Let
$A_1, \dots, A_K$ be measurable, pairwise disjoint sets whose union is $\alpha$, and let $\theta$ be
a real number such that $x \mapsto (\partial_\theta u(x;\theta))^2 / u(x;\theta)$, read as $0$
where $u(x;\theta) = 0$, is integrable. Then the information of the binned Poisson counts is at
most the information of the point-process likelihood:
$$I_{\mathrm{bin}}(\theta) = \sum_{k=1}^{K}
  \frac{\big(\int_{A_k} \partial_\theta u(x;\theta)\, d\mu(x)\big)^2}
    {\int_{A_k} u(x;\theta)\, d\mu(x)}
  \le \int \frac{(\partial_\theta u(x;\theta))^2}{u(x;\theta)}\, d\mu(x)
  = I_{\mathrm{unbin}}(\theta),$$
where a set with $\int_{A_k} u(x;\theta)\, d\mu(x) = 0$, or on which $u(\cdot\,;\theta)$ is not
integrable, contributes $0$ to the sum. The right side is the information of the point-process
likelihood by the source's (16) (§3.1, p. 12). In the source, $\mu$ is Lebesgue measure on a
domain $\Omega \subseteq \mathbb{R}^d$.

Source: [C. E. Miles, S. A. McKinley, F. Ding, R. B. Lehoucq, *Inferring stochastic rates from
heterogeneous snapshots of particle positions* (§4.4, Proposition 4.3, (41)–(45),
pp. 21–22)][miles2023snapshots]. -/
public theorem binnedInformation_le_fisherInformation {μ : Measure α} {u : ℝ → α → ℝ} {K : ℕ}
    {A : Fin K → Set α} (hA : ∀ k, MeasurableSet (A k)) (hdisj : Pairwise (Disjoint on A))
    (hcover : ⋃ k, A k = Set.univ) {θ : ℝ} (hu : ∀ t x, 0 ≤ u t x)
    (hI : Integrable (fun x => deriv (fun t => u t x) θ ^ 2 / u θ x) μ) :
    binnedInformation μ u A θ ≤ fisherInformation μ u θ := by
  -- The derivative vanishes where `u θ` does, since `θ` is then a minimum of `t ↦ u t x`.
  have hw : ∀ x, u θ x = 0 → deriv (fun t => u t x) θ = 0 := fun x hx =>
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => by
      simp only
      rw [hx]
      exact hu t x)
  have hsplit : fisherInformation μ u θ =
      ∑ k, ∫ x in A k, deriv (fun t => u t x) θ ^ 2 / u θ x ∂μ := by
    rw [← integral_iUnion_fintype hA hdisj fun _ => hI.integrableOn, hcover,
      Measure.restrict_univ]
    rfl
  rw [hsplit]
  exact Finset.sum_le_sum fun k _ => sq_setIntegral_div_le (hu θ) hw hI.integrableOn

-- When each bin holds at most one point of `x`, the binned likelihood of the counts of `x` is
-- `exp (-∫ u θ ∂μ) * ∏ i, ∫_{A (b i)} u θ ∂μ`, where `b i` is the bin of the point `x i`
-- (Miles–McKinley–Ding–Lehoucq, §4.3, (36), p. 21).
open Classical in
public theorem binnedLikelihood_eq_of_injective {μ : Measure α} {u : Θ → α → ℝ} {K : ℕ}
    {A : Fin K → Set α} (hA : ∀ k, MeasurableSet (A k)) (hdisj : Pairwise (Disjoint on A))
    (hcover : ⋃ k, A k = Set.univ) {θ : Θ} (hint : Integrable (u θ) μ) {n : ℕ} (x : Fin n → α)
    {b : Fin n → Fin K} (hb : ∀ i, x i ∈ A (b i)) (hinj : Function.Injective b) :
    binnedLikelihood μ u A θ (fun k => (Finset.univ.filter fun i => x i ∈ A k).card) =
      Real.exp (-∫ y, u θ y ∂μ) * ∏ i, ∫ y in A (b i), u θ y ∂μ := by
  set m : Fin K → ℝ := fun k => ∫ y in A k, u θ y ∂μ with hm_def
  -- The point `x i` lies in `A k` exactly when `k = b i`.
  have hmem : ∀ i k, x i ∈ A k ↔ b i = k := fun i k => by
    refine ⟨fun h => ?_, fun h => h ▸ hb i⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hb i) h
  have hcount : ∀ k, (Finset.univ.filter fun i => x i ∈ A k).card =
      if k ∈ Finset.univ.image b then 1 else 0 := fun k => by
    simp_rw [hmem]
    split_ifs with hk
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.card_eq_one]
      exact ⟨i, Finset.ext fun j => by simp [hinj.eq_iff]⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have htotal : ∫ y, u θ y ∂μ = ∑ k, m k := by
    rw [← integral_iUnion_fintype hA hdisj fun _ => hint.integrableOn, hcover,
      Measure.restrict_univ]
  unfold binnedLikelihood poissonLik
  simp_rw [hcount]
  have hfac : ∀ k, (Nat.factorial (if k ∈ Finset.univ.image b then 1 else 0) : ℝ) = 1 := fun k => by
    split_ifs <;> simp
  simp_rw [hfac, div_one, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_image fun i _ j _ h => hinj h,
    ← Real.exp_sum, htotal, Finset.sum_neg_distrib]

end MathlibExt.Probability.Statistics.PointProcessLikelihood
