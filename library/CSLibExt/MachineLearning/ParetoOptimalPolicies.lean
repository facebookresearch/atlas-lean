/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pareto optimality for finitely many rewards on a finite answer set, with a common KL penalty

A model has to satisfy several rewards $r_1, \dots, r_K$ at once, with the same penalty
$\beta \mathrm{KL}(\pi \parallel q)$ for leaving a reference distribution $q$, where $\beta > 0$.
The objective of a policy $\pi$ for the $i$-th reward is
$J_i(\pi) = \mathbb{E}_\pi r_i - \beta \mathrm{KL}(\pi \parallel q) \in [-\infty, \infty)$, and
$-\infty$ when $\pi$ charges an answer that $q$ never gives. One policy $\pi^{(i)}$ is tuned for
each reward. Which policies are the best compromises, and does one have to train again for each
choice of weights?

* **No new training.** For real weights $w_i$ of sum $1$, of any sign, the optimal policy of the
  weighted reward $\sum_i w_i r_i$ is, on the support of $q$, the normalized product
  $\prod_i (\pi^{(i)})^{w_i}$ of powers of the tuned policies.
* **All the compromises.** For $\beta > 0$ and at least one reward, a policy is Pareto-optimal (no
  other policy is at least as good for every reward and better for one) exactly when it is weakly
  Pareto-optimal (no other policy is better for every reward), and exactly when it is the optimal
  policy of a weighted average $\sum_i w_i r_i$ with weights $w_i \ge 0$ of sum $1$.
* **In practice.** The Pareto-optimal policies are thus exactly the normalized products of powers of
  the tuned policies with weights in the simplex, on the support of $q$ and $0$ elsewhere: every
  compromise is obtained from the $K$ tuned policies without further training. This concerns the
  exact optima; approximation by trained networks is not treated.

## Main statements

* `optimalPolicy_weighted_eq_prod`: the optimal policy of a weighted reward as a product of powers.
* `pareto_optimal_iff`: Pareto-optimal, weakly Pareto-optimal and optimal for a weighted average.

## Proof

* **Products.** On the support of $q$, the product $\prod_i (q e^{r_i/\beta}/Z_i)^{w_i}$ is
  $q^{\sum_i w_i} e^{\sum_i w_i r_i/\beta} / \prod_i Z_i^{w_i}$, and $\sum_i w_i = 1$.
* **Weights give Pareto-optimal policies.**
  $\sum_i w_i J_i(\pi) = \mathbb{E}_\pi (\sum_i w_i r_i) - \beta \mathrm{KL}(\pi \parallel q)$ has
  the optimal policy of $\sum_i w_i r_i$ as its only maximizer; a policy at least as good for every
  reward would be another maximizer.
* **Weakly Pareto-optimal policies come from weights.** Such a policy $\pi$ has finite objectives,
  since $q$ is better for every reward than a policy with infinite divergence. The points of
  $\mathbb{R}^K$ below the objectives of some policy of finite divergence form a convex set, since
  the relative entropy is convex in the policy; it does not meet the open set of points above
  $J(\pi)$ in every coordinate. A separating hyperplane has a normal with nonnegative coordinates,
  not all $0$, which give the weights; then $\pi$ maximizes $\sum_i w_i J_i$ and is the optimal
  policy of the weighted reward.

## References

* R. Shi, Y. Chen, Y. Hu, A. Liu, H. Hajishirzi, N. A. Smith and S. S. Du, *Decoding-Time Language
  Model Alignment with Multiple Objectives*, NeurIPS 2024 (not read; unverified).
-/

@[expose] public section

open MeasureTheory InformationTheory Finset
open Cslib.MachineLearning.KLRegularizedReward
open scoped ENNReal

namespace Cslib.MachineLearning.ParetoOptimalPolicies

variable {ι X Y : Type*}

/-! ### Pareto optimality -/

/-- **Pareto optimality for a family of objectives.** Let $I$ be a set of indices, $X$ a set and
$J_i : X \to V$, $i \in I$, objectives with values in a preordered set $V$. A point $a \in X$ is
Pareto-optimal if there is no $a' \in X$ with $J_i(a) \le J_i(a')$ for every $i$ and $J_i(a) <
J_i(a')$ for some $i$.

Source: introduced here as notation. -/
def IsParetoOptimal {α β : Type*} [Preorder β] (J : ι → α → β) (a : α) : Prop :=
  ¬ ∃ a', (∀ i, J i a ≤ J i a') ∧ ∃ i, J i a < J i a'

/-- **Weak Pareto optimality for a family of objectives.** Let $I$ be a set of indices, $X$ a set
and $J_i : X \to V$, $i \in I$, objectives with values in a preordered set $V$. A point $a \in X$ is
weakly Pareto-optimal if there is no $a' \in X$ with $J_i(a) < J_i(a')$ for every $i$; when $I$ is
empty and $X$ is not, no point is weakly Pareto-optimal.

Source: introduced here as notation. -/
def IsWeaklyParetoOptimal {α β : Type*} [Preorder β] (J : ι → α → β) (a : α) : Prop :=
  ¬ ∃ a', ∀ i, J i a < J i a'

variable [Fintype ι] [Fintype Y]

-- The weights of a distribution, as real numbers, add up to `1`.
private theorem sum_toReal (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]

/-! ### Products of the tuned policies -/

-- On the support of the reference, the product of the powers `w_i` of the tuned policies is the
-- reference times `exp ((Σ_i w_i r_i) / β)`, divided by `Π_i Z_i^{w_i}`.
private theorem prod_rpow_optimalPolicy (r : ι → X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (y : Y) (hy : πref x y ≠ 0) :
    ∏ i, (optimalPolicy (r i) πref β x y).toReal ^ w i =
      (πref x y).toReal * Real.exp ((∑ i, w i * r i (x, y)) / β) /
        ∏ i, partitionFunction (r i) πref β x ^ w i := by
  have hq : 0 < (πref x y).toReal := ENNReal.toReal_pos hy ((πref x).apply_ne_top y)
  have hterm : ∀ i, (optimalPolicy (r i) πref β x y).toReal ^ w i =
      (πref x y).toReal ^ w i * Real.exp (w i * r i (x, y) / β) /
        partitionFunction (r i) πref β x ^ w i := by
    intro i
    rw [optimalPolicy_toReal, Real.div_rpow (mul_nonneg hq.le (Real.exp_pos _).le)
      (partitionFunction_pos _ _ _ _).le, Real.mul_rpow hq.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3
    ring
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    ← Real.rpow_sum_of_pos hq, hw, Real.rpow_one, ← Real.exp_sum, Finset.sum_div]

/-! ### The objective as a real number -/

-- The objective of a policy, as a real number:
-- `Σ_y δ(y) r(x, y) - β Σ_y δ(y) log (δ(y) / q(y))`.
private noncomputable def realObjective (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (δ : PMF Y) : ℝ :=
  ∑ y, (δ y).toReal * r (x, y) -
    β * ∑ y, (δ y).toReal * Real.log ((δ y).toReal / (πref x y).toReal)

-- A weighted average of the real objectives, with weights of sum `1`, is the real objective of the
-- weighted reward.
private theorem sum_mul_realObjective (r : ι → X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (δ : PMF Y) :
    ∑ i, w i * realObjective (r i) πref β x δ =
      realObjective (fun p ↦ ∑ i, w i * r i p) πref β x δ := by
  simp only [realObjective, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← Finset.sum_mul, hw, one_mul]

/-! ### Mixtures -/

-- The mixture `t δ₁ + (1 - t) δ₂` of two distributions.
private noncomputable def mixture {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (δ₁ δ₂ : PMF Y) : PMF Y :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (t * (δ₁ y).toReal + (1 - t) * (δ₂ y).toReal)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ add_nonneg
      (mul_nonneg ht0 ENNReal.toReal_nonneg) (mul_nonneg (by linarith) ENNReal.toReal_nonneg),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_toReal, sum_toReal]
    norm_num)

-- The values of a mixture.
private theorem mixture_toReal {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (δ₁ δ₂ : PMF Y) (y : Y) :
    (mixture ht0 ht1 δ₁ δ₂ y).toReal = t * (δ₁ y).toReal + (1 - t) * (δ₂ y).toReal := by
  rw [mixture, PMF.ofFintype_apply, ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg ht0 ENNReal.toReal_nonneg) (mul_nonneg (by linarith) ENNReal.toReal_nonneg))]

-- `p log (p / c)` is convex in `p ≥ 0`.
private theorem mul_log_div_convex {p₁ p₂ c t : ℝ} (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (hc : 0 ≤ c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * p₁ + (1 - t) * p₂) * Real.log ((t * p₁ + (1 - t) * p₂) / c) ≤
      t * (p₁ * Real.log (p₁ / c)) + (1 - t) * (p₂ * Real.log (p₂ / c)) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hsplit : ∀ p, 0 ≤ p → p * Real.log (p / c) = p * Real.log p - p * Real.log c := by
    intro p hp
    rcases hp.eq_or_lt with rfl | hp
    · simp
    · rw [Real.log_div hp.ne' hc.ne']
      ring
  have hm : 0 ≤ t * p₁ + (1 - t) * p₂ :=
    add_nonneg (mul_nonneg ht0 h1) (mul_nonneg (by linarith) h2)
  have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.2 h1) (Set.mem_Ici.2 h2) ht0
    (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at hconv
  rw [hsplit _ hm, hsplit _ h1, hsplit _ h2]
  nlinarith [hconv]

-- The mixture of two distributions that charge only answers that the reference gives charges
-- only such answers, and its real objective is at least the mixture of their real objectives.
private theorem realObjective_mixture (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 ≤ β)
    (x : X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {δ₁ δ₂ : PMF Y}
    (h1 : ∀ y, πref x y = 0 → δ₁ y = 0) (h2 : ∀ y, πref x y = 0 → δ₂ y = 0) :
    (∀ y, πref x y = 0 → mixture ht0 ht1 δ₁ δ₂ y = 0) ∧
      t * realObjective r πref β x δ₁ + (1 - t) * realObjective r πref β x δ₂ ≤
        realObjective r πref β x (mixture ht0 ht1 δ₁ δ₂) := by
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · rw [mixture, PMF.ofFintype_apply, h1 y hy, h2 y hy]
    simp
  have hlog : ∑ y, (mixture ht0 ht1 δ₁ δ₂ y).toReal *
      Real.log ((mixture ht0 ht1 δ₁ δ₂ y).toReal / (πref x y).toReal) ≤
      t * ∑ y, (δ₁ y).toReal * Real.log ((δ₁ y).toReal / (πref x y).toReal) +
        (1 - t) * ∑ y, (δ₂ y).toReal * Real.log ((δ₂ y).toReal / (πref x y).toReal) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [mixture_toReal]
    exact mul_log_div_convex ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ht0 ht1
  have hlin : ∑ y, (mixture ht0 ht1 δ₁ δ₂ y).toReal * r (x, y) =
      t * ∑ y, (δ₁ y).toReal * r (x, y) + (1 - t) * ∑ y, (δ₂ y).toReal * r (x, y) := by
    simp only [mixture_toReal, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [realObjective]
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left hlog hβ]

/-! ### The objective as an extended real number -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- For a policy that charges only answers that the reference gives, the objective is the real
-- objective.
private theorem promptObjective_eq_real (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    {δ : PMF Y} (hδ : ∀ y, πref x y = 0 → δ y = 0) :
    promptObjective r πref β x δ = (realObjective r πref β x δ : EReal) :=
  promptObjective_eq_coe r πref β x (toMeasure_absolutelyContinuous hδ)

omit [Fintype Y] in
-- Absolute continuity of the measures of two distributions, pointwise.
private theorem ac_iff {p q : PMF Y} :
    p.toMeasure ≪ q.toMeasure ↔ ∀ y, q y = 0 → p y = 0 := by
  rw [PMF.toMeasure_absolutelyContinuous_iff]
  refine ⟨fun h y hq ↦ ?_, fun h y hy ↦ ?_⟩
  · by_contra hp
    exact (PMF.mem_support_iff _ _).1 (h ((PMF.mem_support_iff _ _).2 hp)) hq
  · exact (PMF.mem_support_iff _ _).2 fun hq ↦ (PMF.mem_support_iff _ _).1 hy (h y hq)

-- For a policy that charges an answer that the reference never gives, the objective is `-∞`.
private theorem promptObjective_eq_bot (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β)
    (x : X) {δ : PMF Y} (hδ : ¬ ∀ y, πref x y = 0 → δ y = 0) :
    promptObjective r πref β x δ = ⊥ :=
  (promptObjective_eq_bot_iff r πref hβ x δ).2 fun h ↦ hδ (ac_iff.1 h)

/-! ### Separation -/

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- If no policy charging only answers that the reference gives has a larger real objective for
-- every reward than `π`, then `π` maximizes a weighted average of the real objectives, with
-- weights `≥ 0` of sum `1`, among such policies.
private theorem exists_weights (r : ι → X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 ≤ β)
    (x : X) {π : PMF Y} (hπ : ∀ y, πref x y = 0 → π y = 0)
    (hweak : ∀ π' : PMF Y, (∀ y, πref x y = 0 → π' y = 0) →
      ¬ ∀ i, realObjective (r i) πref β x π < realObjective (r i) πref β x π') :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ π' : PMF Y,
      (∀ y, πref x y = 0 → π' y = 0) →
        ∑ i, w i * realObjective (r i) πref β x π' ≤ ∑ i, w i * realObjective (r i) πref β x π := by
  classical
  set J : PMF Y → ι → ℝ := fun δ i ↦ realObjective (r i) πref β x δ with hJ
  set a := J π with ha
  set O : Set (ι → ℝ) := {v | ∀ i, a i < v i} with hO
  set C : Set (ι → ℝ) := {v | ∃ π' : PMF Y, (∀ y, πref x y = 0 → π' y = 0) ∧ ∀ i, v i ≤ J π' i}
    with hC
  have hOopen : IsOpen O := by
    have e : O = ⋂ i, {v : ι → ℝ | a i < v i} := by
      ext v
      simp [hO]
    rw [e]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hOconv : Convex ℝ O := by
    intro v hv v' hv' s t hs ht hst i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : min (v i - a i) (v' i - a i) ≤ v i - a i := min_le_left _ _
    have h2 : min (v i - a i) (v' i - a i) ≤ v' i - a i := min_le_right _ _
    have hm : 0 < min (v i - a i) (v' i - a i) :=
      lt_min (by linarith [hv i]) (by linarith [hv' i])
    set m := min (v i - a i) (v' i - a i)
    have e1 : s * m + t * m = m := by rw [← add_mul, hst, one_mul]
    have e2 : s * a i + t * a i = a i := by rw [← add_mul, hst, one_mul]
    have k1 := mul_le_mul_of_nonneg_left h1 hs
    have k2 := mul_le_mul_of_nonneg_left h2 ht
    nlinarith
  have hCconv : Convex ℝ C := by
    rintro v ⟨δ₁, h₁, hv⟩ v' ⟨δ₂, h₂, hv'⟩ s t hs ht hst
    have ht' : t = 1 - s := by linarith
    subst ht'
    have hs1 : s ≤ 1 := by linarith
    obtain ⟨hmix, -⟩ := realObjective_mixture (r := fun _ ↦ 0) πref hβ x hs hs1 h₁ h₂
    refine ⟨mixture hs hs1 δ₁ δ₂, hmix, fun i ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h := (realObjective_mixture (r i) πref hβ x hs hs1 h₁ h₂).2
    have h1 := mul_le_mul_of_nonneg_left (hv i) hs
    have h2 := mul_le_mul_of_nonneg_left (hv' i) ht
    simp only [hJ] at h1 h2 ⊢
    linarith
  have hdisj : Disjoint O C := by
    refine Set.disjoint_left.2 fun v hvO hvC ↦ ?_
    obtain ⟨π', hπ', hle⟩ := hvC
    exact hweak π' hπ' fun i ↦ lt_of_lt_of_le (hvO i) (hle i)
  obtain ⟨f, u, hfO, hfC⟩ := geometric_hahn_banach_open hOconv hOopen hCconv hdisj
  set c : ι → ℝ := fun i ↦ f (fun j ↦ if i = j then 1 else 0) with hc
  have hf : ∀ v, f v = ∑ i, v i * c i := fun v ↦ by
    rw [show f v = (f : (ι → ℝ) →ₗ[ℝ] ℝ) v from rfl, LinearMap.pi_apply_eq_sum_univ]
    rfl
  have haC : a ∈ C := ⟨π, hπ, fun i ↦ le_rfl⟩
  have hua : u ≤ f a := hfC a haC
  -- the coefficients are nonpositive, since `C` is closed downwards
  have hcneg : ∀ i, c i ≤ 0 := by
    intro i
    by_contra hci
    push Not at hci
    set τ := (f a - u + 1) / c i with hτ
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hci.le
    have hmem : (fun j ↦ a j - τ * (if i = j then 1 else 0)) ∈ C := by
      refine ⟨π, hπ, fun j ↦ ?_⟩
      have : 0 ≤ τ * (if i = j then (1 : ℝ) else 0) := by
        split_ifs
        · linarith
        · simp
      change a j - _ ≤ a j
      linarith
    have h := hfC _ hmem
    rw [hf] at h
    have e : ∑ j, (a j - τ * (if i = j then 1 else 0)) * c j = f a - τ * c i := by
      rw [hf a]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [e, hτ, div_mul_cancel₀ _ hci.ne'] at h
    linarith
  -- the sum of the coefficients is negative
  have hshift : ∀ ε : ℝ, 0 < ε → f a + ε * ∑ i, c i < u := by
    intro ε hε
    have hmem : (fun i ↦ a i + ε) ∈ O := fun i ↦ by simp only []; linarith
    have h := hfO _ hmem
    rw [hf] at h
    have e : ∑ i, (a i + ε) * c i = f a + ε * ∑ i, c i := by
      rw [hf a, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [e] at h
  have hcsum : ∑ i, c i < 0 := by
    have := hshift 1 one_pos
    linarith
  have hfa : f a ≤ u := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set S := ∑ i, c i with hS
    have hpos : 0 < -S := by linarith
    have h := hshift (ε / -S) (div_pos hε hpos)
    have e : ε / -S * S = -ε := by
      have hS0 : S ≠ 0 := by linarith
      field_simp
    linarith
  set W := -∑ i, c i with hW
  have hW0 : 0 < W := by linarith
  refine ⟨fun i ↦ -c i / W, fun i ↦ div_nonneg (by linarith [hcneg i]) hW0.le, ?_, fun π' hπ' ↦ ?_⟩
  · rw [← Finset.sum_div, Finset.sum_neg_distrib, div_self hW0.ne']
  · have hC' : J π' ∈ C := ⟨π', hπ', fun i ↦ le_rfl⟩
    have h1 := hfC _ hC'
    rw [hf] at h1
    have h2 : ∑ i, a i * c i ≤ u := by rw [← hf]; exact hfa
    have e : ∀ δ : PMF Y, ∑ i, -c i / W * realObjective (r i) πref β x δ =
        -(∑ i, J δ i * c i) / W := fun δ ↦ by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [hJ]; ring
    rw [e, e]
    exact div_le_div_of_nonneg_right (by linarith) hW0.le

/-! ### The theorems -/

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **For finitely many rewards on a finite set of answers with a common KL penalty $\beta > 0$ and
real weights of sum $1$, the optimal policy of the weighted reward is, on the support of the
reference distribution, the normalized product of powers of the policies tuned for each reward.**
Let $X$ be a type of prompts, $x \in X$, $Y$ a finite set of answers, $q = \pi_{\mathrm{ref}}(\cdot
\mid x)$ a reference distribution on $Y$ and $r_i(x, y)$, $i \in I$, finitely many rewards. For a
reward $r$ and a real number $\beta$ let $\pi_r(y) = q(y) e^{r(x, y)/\beta} / \sum_{y'} q(y')
e^{r(x, y')/\beta}$, with $r/0 = 0$; for $\beta > 0$ this is the optimal policy of KL-regularized
reward maximization. Write $\pi^{(i)}$ for $\pi_{r_i}$, the policy tuned for the $i$-th reward when
$\beta > 0$. For real weights $w_i$ of sum $1$, of any sign, and every answer $y$ with $q(y) > 0$,
$$\pi_{\sum_i w_i r_i}(y) = \frac{\prod_i \pi^{(i)}(y)^{w_i}} {\sum_{y' : q(y') > 0} \prod_i
\pi^{(i)}(y')^{w_i}}.$$

Source: for nonnegative weights and $\beta > 0$, the combination of the tuned policies by a
normalized product of powers is the decoding of R. Shi, Y. Chen, Y. Hu, A. Liu, H. Hajishirzi, N. A.
Smith and S. S. Du, *Decoding-Time Language Model Alignment with Multiple Objectives*, NeurIPS 2024
(not read; unverified). Derived here: the statement for real weights of sum $1$ and every real
$\beta$, with $r/0 = 0$, and the proof. -/
theorem optimalPolicy_weighted_eq_prod (r : ι → X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ∀ y, πref x y ≠ 0 →
      (optimalPolicy (fun p ↦ ∑ i, w i * r i p) πref β x y).toReal =
        (∏ i, (optimalPolicy (r i) πref β x y).toReal ^ w i) /
          ∑ y' with πref x y' ≠ 0, ∏ i, (optimalPolicy (r i) πref β x y').toReal ^ w i := by
  classical
  set P := ∏ i, partitionFunction (r i) πref β x ^ w i with hP
  have hP0 : 0 < P := Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (partitionFunction_pos _ _ _ _) _
  have hsum : ∑ y' with πref x y' ≠ 0, ∏ i, (optimalPolicy (r i) πref β x y').toReal ^ w i =
      partitionFunction (fun p ↦ ∑ i, w i * r i p) πref β x / P := by
    rw [Finset.sum_congr rfl fun y' hy' ↦
      prod_rpow_optimalPolicy r πref β x w hw y' (Finset.mem_filter.1 hy').2, ← Finset.sum_div,
      partitionFunction, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  intro y hy
  rw [prod_rpow_optimalPolicy r πref β x w hw y hy, ← hP, hsum, optimalPolicy_toReal]
  have hZ := partitionFunction_pos (fun p ↦ ∑ i, w i * r i p) πref β x
  field_simp

/-- **For finitely many rewards, at least one, on a finite set of answers with a common KL penalty
$\beta > 0$, a distribution is Pareto-optimal exactly when it is weakly Pareto-optimal, and exactly
when it is the optimal policy of a weighted average of the rewards with nonnegative weights of sum
$1$.** Let $X$ be a type of prompts, $x \in X$, $Y$ a finite set of answers, $q =
\pi_{\mathrm{ref}}(\cdot \mid x)$ a reference distribution on $Y$ and $r_i(x, y)$, $i \in I$,
finitely many rewards. Let $\beta > 0$ and assume there is at least one reward. For a reward $r$,
the optimal policy of KL-regularized reward maximization with the coefficient $\beta$ is $\pi_r(y) =
q(y) e^{r(x, y)/\beta} / \sum_{y'} q(y') e^{r(x, y')/\beta}$; write $\pi^{(i)}$ for the optimal
policy of $r_i$, the policy tuned for the $i$-th reward. The objective of a distribution $\pi$ on
$Y$ for the $i$-th reward is $$J_i(\pi) = \sum_y \pi(y) r_i(x, y) - \beta \mathrm{KL}(\pi \parallel
q) \in [-\infty, \infty),$$ which is $-\infty$ when $\pi$ charges an answer that $q$ never gives. A
distribution $\pi$ is Pareto-optimal if no other distribution is at least as good for every reward
and better for one, and weakly Pareto-optimal if no other distribution is better for every reward;
the competitors are all distributions on $Y$.

1. $\pi$ is Pareto-optimal exactly when it is weakly Pareto-optimal.
2. $\pi$ is weakly Pareto-optimal exactly when $\pi = \pi_{\sum_i w_i r_i}$ for some weights
   $w_i \ge 0$ of sum $1$.

So the Pareto-optimal policies are exactly the optimal policies of the weighted averages of the
rewards with weights $\ge 0$ of sum $1$, which are the normalized products of powers of the tuned
policies on the support of $q$, and $0$ elsewhere.

Source: The characterization of weakly Pareto-optimal points of a convex problem as maximizers of
weighted sums with nonnegative weights, not all zero, is classical in multi-objective convex
optimization. Combining the tuned policies to obtain compromises between several rewards is the
subject of R. Shi, Y. Chen, Y. Hu, A. Liu, H. Hajishirzi, N. A. Smith and S. S. Du, *Decoding-Time
Language Model Alignment with Multiple Objectives*, NeurIPS 2024 (not read; unverified). Derived
here: the two equivalences for this extended-real objective with all distributions as
competitors. -/
theorem pareto_optimal_iff (r : ι → X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    [Nonempty ι] (π : PMF Y) :
    (IsParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ) π ↔
      IsWeaklyParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ) π) ∧
    (IsWeaklyParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ) π ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        π = optimalPolicy (fun p ↦ ∑ i, w i * r i p) πref β x) := by
  classical
  -- the optimal policy of a weighted reward is Pareto-optimal
  have hw_pareto : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      IsParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ)
        (optimalPolicy (fun p ↦ ∑ i, w i * r i p) πref β x) := by
    intro w hw0 hw1
    set rw : X × Y → ℝ := fun p ↦ ∑ i, w i * r i p with hrw
    set πw := optimalPolicy rw πref β x with hπw
    have hacw : ∀ y, πref x y = 0 → πw y = 0 := fun y hy ↦
      (optimalPolicy_eq_zero_iff _ _ β x y).2 hy
    rintro ⟨π', hle, j, hlt⟩
    simp only at hle hlt
    -- the competitor charges only answers that the reference gives
    have hac' : ∀ y, πref x y = 0 → π' y = 0 := by
      by_contra h
      have hj := hle j
      rw [promptObjective_eq_bot (r j) πref hβ x h, promptObjective_eq_real _ _ _ _ hacw] at hj
      exact EReal.coe_ne_bot _ (le_bot_iff.1 hj)
    have hreal : ∀ i, realObjective (r i) πref β x πw ≤ realObjective (r i) πref β x π' := by
      intro i
      have hi := hle i
      rwa [promptObjective_eq_real _ _ _ _ hacw, promptObjective_eq_real _ _ _ _ hac',
        EReal.coe_le_coe_iff] at hi
    have hrealj : realObjective (r j) πref β x πw < realObjective (r j) πref β x π' := by
      rwa [promptObjective_eq_real _ _ _ _ hacw, promptObjective_eq_real _ _ _ _ hac',
        EReal.coe_lt_coe_iff] at hlt
    have hsum : realObjective rw πref β x πw ≤ realObjective rw πref β x π' := by
      rw [← sum_mul_realObjective r πref β x w hw1, ← sum_mul_realObjective r πref β x w hw1]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hreal i) (hw0 i)
    -- so the competitor maximizes the objective of the weighted reward
    have hmax := (promptObjective_eq_iff rw πref hβ x πw).2 rfl
    rw [promptObjective_eq_real _ _ _ _ hacw] at hmax
    have heq : promptObjective rw πref β x π' =
        ((β * Real.log (partitionFunction rw πref β x) : ℝ) : EReal) := by
      refine le_antisymm (promptObjective_le rw πref hβ x π') ?_
      rw [← hmax, promptObjective_eq_real _ _ _ _ hac']
      exact EReal.coe_le_coe_iff.2 hsum
    have h' := (promptObjective_eq_iff rw πref hβ x π').1 heq
    rw [← hπw] at h'
    rw [h'] at hrealj
    exact lt_irrefl _ hrealj
  -- Pareto-optimal policies are weakly Pareto-optimal
  have hpw : IsParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ) π →
      IsWeaklyParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ) π :=
    fun h ⟨π', hlt⟩ ↦ h ⟨π', fun i ↦ (hlt i).le, Classical.arbitrary ι, hlt _⟩
  -- weakly Pareto-optimal policies are optimal for a weighted reward
  have hww : IsWeaklyParetoOptimal (fun i δ ↦ promptObjective (r i) πref β x δ) π →
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        π = optimalPolicy (fun p ↦ ∑ i, w i * r i p) πref β x := by
    intro h
    have hac : ∀ y, πref x y = 0 → π y = 0 := by
      by_contra hn
      refine h ⟨πref x, fun i ↦ ?_⟩
      simp only []
      rw [promptObjective_eq_bot _ _ hβ x hn, promptObjective_eq_real _ _ _ _ fun y hy ↦ hy]
      exact EReal.bot_lt_coe _
    obtain ⟨w, hw0, hw1, hmaxw⟩ := exists_weights r πref hβ.le x hac fun π' hπ' hlt ↦
      h ⟨π', fun i ↦ by
        simp only []
        rw [promptObjective_eq_real _ _ _ _ hac, promptObjective_eq_real _ _ _ _ hπ']
        exact EReal.coe_lt_coe_iff.2 (hlt i)⟩
    refine ⟨w, hw0, hw1, ?_⟩
    set rw : X × Y → ℝ := fun p ↦ ∑ i, w i * r i p with hrw
    have hacw : ∀ y, πref x y = 0 → optimalPolicy rw πref β x y = 0 := fun y hy ↦
      (optimalPolicy_eq_zero_iff _ _ β x y).2 hy
    have h1 := hmaxw _ hacw
    rw [sum_mul_realObjective r πref β x w hw1, sum_mul_realObjective r πref β x w hw1] at h1
    have hmax := (promptObjective_eq_iff rw πref hβ x (optimalPolicy rw πref β x)).2 rfl
    rw [promptObjective_eq_real _ _ _ _ hacw] at hmax
    refine (promptObjective_eq_iff rw πref hβ x π).1
      (le_antisymm (promptObjective_le rw πref hβ x π) ?_)
    rw [← hmax, promptObjective_eq_real _ _ _ _ hac]
    exact EReal.coe_le_coe_iff.2 h1
  refine ⟨⟨hpw, fun h ↦ ?_⟩, ⟨hww, ?_⟩⟩
  · obtain ⟨w, hw0, hw1, rfl⟩ := hww h
    exact hw_pareto w hw0 hw1
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact hpw (hw_pareto w hw0 hw1)

end Cslib.MachineLearning.ParetoOptimalPolicies
