/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Probability.OccupancyAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gradient flows of a product and of a sum of logistic functions

For a real vector `θ = (θ_1, …, θ_m)` let `σ(x) = 1/(1 + e^{-x})` be the logistic function,
`J₁(θ) = σ(θ_1) ⋯ σ(θ_m)` and `J₂(θ) = σ(θ_1) + ⋯ + σ(θ_m)`.

* `gradientFlow_prod_sigmoid_sum_sigmoid`: the partial derivatives are
  `∂J₁/∂θ_i = (1 - σ(θ_i)) J₁(θ)` and `∂J₂/∂θ_i = σ(θ_i)(1 - σ(θ_i))`. Along a solution of the
  gradient flow `θ' = ∇J₁` whose coordinates are all equal at every time (an assumption), each
  `p = σ(θ_i)` satisfies `p' = p^{m+1}(1 - p)²`; along any solution of `θ' = ∇J₂`, each
  `p_i = σ(θ_i)` satisfies `p_i' = p_i²(1 - p_i)²`.
* `tendsto_prod_sigmoid_iff_tendsto_sum_sigmoid`: `J₁(θ) ≤ σ(θ_k)` for every `k` and
  `1 - J₁(θ) ≤ m - J₂(θ) ≤ m (1 - J₁(θ))`; so along any filter, `J₁ → 1` exactly when
  `J₂ → m`, exactly when every `σ(θ_i) → 1`.
* `time_to_half_of_hasDerivWithinAt`: let `m ≥ 1`, `T` real and `p` a real function with
  `p(0) = p₀ > 0` and `p' = p^{m+1}(1 - p)²` at every time of `[0, T]`, derivatives taken within
  `[0, T]`; the existence of `p` is not claimed. Every time `t ∈ [0, T]` with `p(t) ≥ 1/2` is at
  least `(1/p₀^m - 2^m)/m`, and `p(t) ≥ 1/2` at every `t ∈ [0, T]` with
  `t ≥ 4 (1/p₀^m - 2^m)/m`. For `p₀ ≥ 1/2` both numbers are at most `0`.

**Reading: one reward for all the requirements together, or one for each.** An answer must satisfy
`m` requirements (tests to pass, constraints to respect), met independently, the `i`-th with
probability `p_i = σ(θ_i)` given by its own parameter. The expected all-or-nothing reward, `1` when
every requirement holds, is `J₁`; the expected sum of one reward per requirement is `J₂`. Both
rewards approach their upper bounds together, exactly when every `p_i` tends to `1`. With exact
gradients in continuous time (no sampling, no noise) and every requirement started at `p₀`: under
gradient ascent on `J₁` with equal parameters, each `p_i` follows the first equation; under gradient
ascent on `J₂`, each `p_i` follows the second, which is the first with `m = 1`. So for
`0 < p₀ ≤ 1/2` and `m ≥ 1` the time to raise each `p_i` from `p₀` to `1/2` is between
`(1/p₀^m - 2^m)/m` and four times this number with the all-or-nothing reward, and between `1/p₀ - 2`
and four times this number with one reward per requirement, whatever `m`. For fixed `m`, as
`p₀ → 0`, the first time is of the order of `p₀^{-m}/m` and the second of the order of `1/p₀`; with
`p₀ = 1/10` and `m = 4` they are at least `2496` and at most `32`. With `m = 1` the two rewards are
the same. Equal parameters at every time follow from equal initial parameters by the uniqueness of
solutions (not formalized). Requirements that conflict or depend on each other, and partial rewards
that can be earned without solving the task, are not studied.

The function `1/(m p^m)` decreases at the rate `(1 - p)²`, which lies between `1/4` and `1`
while `0 < p ≤ 1/2`; the solution stays at least `min(p₀, 1/2)`, so it is positive and
nondecreasing.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research
  22(98), 2021 (not read; unverified)
-/

@[expose] public section

open Filter Topology Real

namespace MathlibExt.Analysis.ODE.SigmoidProductFlow

open Finset in
-- The product of the logistic values with one coordinate replaced by `x`: the factor at that
-- coordinate times the product of the others.
private theorem prod_sigmoid_update {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    ∏ j, sigmoid (Function.update θ i x j) = sigmoid x * ∏ j ∈ univ.erase i, sigmoid (θ j) := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

open Finset in
-- The same for the sum.
private theorem sum_sigmoid_update {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    ∑ j, sigmoid (Function.update θ i x j) = sigmoid x + ∑ j ∈ univ.erase i, sigmoid (θ j) := by
  rw [← add_sum_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

open Finset in
-- A product of numbers in `[0, 1]` is at most each factor.
private theorem prod_sigmoid_le {m : ℕ} (θ : Fin m → ℝ) (k : Fin m) :
    ∏ j, sigmoid (θ j) ≤ sigmoid (θ k) := by
  rw [← mul_prod_erase univ _ (mem_univ k)]
  exact mul_le_of_le_one_right (sigmoid_nonneg _)
    (prod_le_one₀ (fun j _ ↦ sigmoid_nonneg _) fun j _ ↦ sigmoid_le_one _)

/-- **For independent requirements met with probabilities $\sigma(\theta_i)$, the gradient of the
all-or-nothing reward $\prod_j \sigma(\theta_j)$ contains the whole product, that of the sum of one
reward per requirement does not; along the gradient flow each probability $p$ follows
$p' = p^{m+1}(1 - p)^2$ in the first case, for equal parameters, and $p' = p^2(1 - p)^2$ in the
second.** Let $m$ be a natural number, $\sigma(x) = 1/(1 + e^{-x})$ the logistic function, and for
$\theta \in \mathbb{R}^m$ let $J_1(\theta) = \prod_j \sigma(\theta_j)$ and
$J_2(\theta) = \sum_j \sigma(\theta_j)$.

1. For every $\theta$ and $i$, the derivative of $J_1$ in the coordinate $\theta_i$ is
   $(1 - \sigma(\theta_i)) J_1(\theta)$.
2. For every $\theta$ and $i$, the derivative of $J_2$ in the coordinate $\theta_i$ is
   $\sigma(\theta_i)(1 - \sigma(\theta_i))$.
3. Let $\theta(t)$ be a solution of the gradient flow of $J_1$, that is
   $\theta_i'(t) = (1 - \sigma(\theta_i(t))) J_1(\theta(t))$ for every $i$ and every real $t$, whose
   coordinates are all equal at every time; this equality is an assumption. Then each
   $p = \sigma(\theta_i)$ satisfies $p' = p^{m+1}(1 - p)^2$ at every time.
4. Let $\theta(t)$ be a solution of the gradient flow of $J_2$, that is
   $\theta_i'(t) = \sigma(\theta_i(t))(1 - \sigma(\theta_i(t)))$ for every $i$ and every real $t$.
   Then each $p_i = \sigma(\theta_i)$ satisfies $p_i' = p_i^2(1 - p_i)^2$ at every time.

For $m$ requirements met independently with probabilities $\sigma(\theta_i)$, $J_1$ is the expected
all-or-nothing reward and $J_2$ the expected sum of one reward per requirement.

Source: derived here. Background: A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory
of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22(98), 2021 (not read; unverified). -/
theorem gradientFlow_prod_sigmoid_sum_sigmoid {m : ℕ} :
    (∀ (θ : Fin m → ℝ) (i : Fin m), HasDerivAt (fun x ↦ ∏ j, sigmoid (Function.update θ i x j))
      ((1 - sigmoid (θ i)) * ∏ j, sigmoid (θ j)) (θ i)) ∧
    (∀ (θ : Fin m → ℝ) (i : Fin m), HasDerivAt (fun x ↦ ∑ j, sigmoid (Function.update θ i x j))
      (sigmoid (θ i) * (1 - sigmoid (θ i))) (θ i)) ∧
    (∀ θ : ℝ → Fin m → ℝ,
      (∀ t i, HasDerivAt (fun s ↦ θ s i) ((1 - sigmoid (θ t i)) * ∏ j, sigmoid (θ t j)) t) →
      (∀ t i j, θ t i = θ t j) → ∀ t i, HasDerivAt (fun s ↦ sigmoid (θ s i))
        (sigmoid (θ t i) ^ (m + 1) * (1 - sigmoid (θ t i)) ^ 2) t) ∧
    (∀ θ : ℝ → Fin m → ℝ,
      (∀ t i, HasDerivAt (fun s ↦ θ s i) (sigmoid (θ t i) * (1 - sigmoid (θ t i))) t) →
      ∀ t i, HasDerivAt (fun s ↦ sigmoid (θ s i))
        (sigmoid (θ t i) ^ 2 * (1 - sigmoid (θ t i)) ^ 2) t) := by
  refine ⟨fun θ i ↦ ?_, fun θ i ↦ ?_, fun θ hθ hsym t i ↦ ?_, fun θ hθ t i ↦ ?_⟩
  · -- The partial derivative of the product.
    simp only [prod_sigmoid_update]
    convert (hasDerivAt_sigmoid (θ i)).mul_const (∏ j ∈ Finset.univ.erase i, sigmoid (θ j))
      using 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  · -- The partial derivative of the sum.
    simp only [sum_sigmoid_update]
    exact (hasDerivAt_sigmoid (θ i)).add_const _
  · -- Along a symmetric solution every factor of the product is the `i`-th one.
    have hprod : ∏ j, sigmoid (θ t j) = sigmoid (θ t i) ^ m := by
      rw [Finset.prod_congr rfl fun j _ ↦ by rw [hsym t j i], Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    refine ((hasDerivAt_sigmoid (θ t i)).comp t (hθ t i)).congr_deriv ?_
    rw [hprod]
    ring
  · refine ((hasDerivAt_sigmoid (θ t i)).comp t (hθ t i)).congr_deriv ?_
    ring

/-- **The all-or-nothing reward tends to its upper bound $1$ exactly when the sum of one reward per
requirement tends to its upper bound $m$, that is, when every probability tends to $1$.** Let $m$
be a natural number, $\sigma(x) = 1/(1 + e^{-x})$ the logistic function, and for
$\theta \in \mathbb{R}^m$ let $J_1(\theta) = \prod_j \sigma(\theta_j)$ and
$J_2(\theta) = \sum_j \sigma(\theta_j)$; their upper bounds are $1$ and $m$.

1. For every $\theta$: $J_1(\theta) \le \sigma(\theta_k)$ for every $k$, and
   $1 - J_1(\theta) \le m - J_2(\theta) \le m (1 - J_1(\theta))$.
2. For every filter $l$ on a set and every family $\theta_a$ of vectors indexed by that set:
   $J_1(\theta_a) \to 1$ along $l$ exactly when $\sigma(\theta_{a, j}) \to 1$ for every $j$, and
   $J_2(\theta_a) \to m$ along $l$ exactly when $\sigma(\theta_{a, j}) \to 1$ for every $j$.

For $m$ requirements met independently with probabilities $\sigma(\theta_i)$, the all-or-nothing
reward and the sum of one reward per requirement approach their upper bounds together.

Source: derived here. Background: A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory
of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22(98), 2021 (not read; unverified). -/
theorem tendsto_prod_sigmoid_iff_tendsto_sum_sigmoid {m : ℕ} {ι : Type*} (l : Filter ι) :
    (∀ θ : Fin m → ℝ, (∀ k, ∏ j, sigmoid (θ j) ≤ sigmoid (θ k)) ∧
      1 - ∏ j, sigmoid (θ j) ≤ m - ∑ j, sigmoid (θ j) ∧
      (m : ℝ) - ∑ j, sigmoid (θ j) ≤ m * (1 - ∏ j, sigmoid (θ j))) ∧
    (∀ θ : ι → Fin m → ℝ,
      (Tendsto (fun a ↦ ∏ j, sigmoid (θ a j)) l (𝓝 1) ↔
        ∀ j, Tendsto (fun a ↦ sigmoid (θ a j)) l (𝓝 1)) ∧
      (Tendsto (fun a ↦ ∑ j, sigmoid (θ a j)) l (𝓝 m) ↔
        ∀ j, Tendsto (fun a ↦ sigmoid (θ a j)) l (𝓝 1))) := by
  -- The comparison of the two rewards with the coordinates.
  have hcmp : ∀ θ : Fin m → ℝ, (∀ k, ∏ j, sigmoid (θ j) ≤ sigmoid (θ k)) ∧
      1 - ∏ j, sigmoid (θ j) ≤ m - ∑ j, sigmoid (θ j) ∧
      (m : ℝ) - ∑ j, sigmoid (θ j) ≤ m * (1 - ∏ j, sigmoid (θ j)) := by
    intro θ
    have hsum : (m : ℝ) - ∑ j, sigmoid (θ j) = ∑ j, (1 - sigmoid (θ j)) := by
      simp [Finset.sum_sub_distrib]
    refine ⟨prod_sigmoid_le θ, ?_, ?_⟩
    · have h := (MathlibExt.Probability.OccupancyAsymptotics.weierstrass_product_bounds
        Finset.univ (fun j ↦ 1 - sigmoid (θ j))
        fun j _ ↦ ⟨by linarith [sigmoid_le_one (θ j)], by linarith [sigmoid_nonneg (θ j)]⟩).2.1
      simp only [sub_sub_cancel] at h
      rw [hsum]
      exact h
    · rw [hsum]
      calc ∑ j, (1 - sigmoid (θ j)) ≤ ∑ _j : Fin m, (1 - ∏ j, sigmoid (θ j)) :=
            Finset.sum_le_sum fun j _ ↦ by linarith [prod_sigmoid_le θ j]
        _ = m * (1 - ∏ j, sigmoid (θ j)) := by simp; ring
  refine ⟨hcmp, fun θ ↦ ⟨⟨fun h j ↦ ?_, fun h ↦ ?_⟩, ⟨fun h j ↦ ?_, fun h ↦ ?_⟩⟩⟩
  · -- The product is below each factor, which is below `1`.
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun a ↦ (hcmp (θ a)).1 j) fun a ↦ sigmoid_le_one _
  · simpa using tendsto_finsetProd Finset.univ fun j _ ↦ h j
  · -- Each factor is at least `1 - (m - ∑)`.
    have hlow : Tendsto (fun a ↦ 1 - ((m : ℝ) - ∑ j, sigmoid (θ a j))) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (m : ℝ))).sub h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun a ↦ ?_)
      fun a ↦ sigmoid_le_one _
    have h1 := (hcmp (θ a)).2.1
    have h2 := (hcmp (θ a)).1 j
    simp only
    linarith
  · simpa using tendsto_finsetSum Finset.univ fun j _ ↦ h j

-- Along a positive solution of `p' = p^(m+1) (1 - p)^2` on a set, the function `1 / (m p^m)`
-- has the derivative `-(1 - p)^2` within that set.
private theorem hasDerivWithinAt_inv_pow {m : ℕ} (hm : 1 ≤ m) {p : ℝ → ℝ} {S : Set ℝ} {s : ℝ}
    (hps : 0 < p s) (hp : HasDerivWithinAt p (p s ^ (m + 1) * (1 - p s) ^ 2) S s) :
    HasDerivWithinAt (fun r ↦ 1 / p r ^ m / m) (-(1 - p s) ^ 2) S s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := ((hp.pow (k + 1)).inv (pow_ne_zero _ hps.ne')).div_const ((k + 1 : ℕ) : ℝ)
  simp only [Pi.pow_apply, Pi.inv_apply] at h
  simp only [one_div]
  convert h using 1
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- **A solution of $p' = p^{m+1}(1 - p)^2$ started at $p_0 > 0$ is at least one half at no time
before $(1/p_0^m - 2^m)/m$, and at every time from four times this number on.** Let $m \ge 1$ be a
natural number, $T$ a real number and $p$ a real function with $p_0 = p(0) > 0$ and
$p'(t) = p(t)^{m+1}(1 - p(t))^2$ at every $t \in [0, T]$, the derivative being taken within
$[0, T]$. The existence of such a function is not claimed.

1. Every $t \in [0, T]$ with $p(t) \ge 1/2$ satisfies $t \ge (1/p_0^m - 2^m)/m$.
2. Every $t \in [0, T]$ with $t \ge 4 (1/p_0^m - 2^m)/m$ satisfies $p(t) \ge 1/2$.

For $p_0 \ge 1/2$ both numbers are at most $0$ and the threshold is already met at time $0$. For
$m$ requirements started at the probability $p_0 \le 1/2$, this bounds the time needed by the
gradient flow of the all-or-nothing reward, and with $m = 1$ that of the reward per requirement, to
raise each probability to one half.

Source: derived here. Background: A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory
of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22(98), 2021 (not read; unverified). -/
theorem time_to_half_of_hasDerivWithinAt {m : ℕ} (hm : 1 ≤ m) {p : ℝ → ℝ} {T : ℝ}
    (hp0 : 0 < p 0)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt p (p t ^ (m + 1) * (1 - p t) ^ 2) (Set.Icc 0 T) t) :
    (∀ t ∈ Set.Icc 0 T, 1 / 2 ≤ p t → (1 / p 0 ^ m - 2 ^ m) / m ≤ t) ∧
    (∀ t ∈ Set.Icc 0 T, 4 * (1 / p 0 ^ m - 2 ^ m) / m ≤ t → 1 / 2 ≤ p t) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcont : ContinuousOn p (Set.Icc 0 T) := fun t ht ↦ (hp t ht).continuousWithinAt
  -- The solution stays above `c = min (p 0) (1/2)`: at a time where it equals `c` it increases.
  set c := min (p 0) (1 / 2) with hc
  have hc0 : 0 < c := lt_min hp0 (by norm_num)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlow : ∀ t ∈ Set.Icc 0 T, c ≤ p t :=
    image_le_of_deriv_right_lt_deriv_boundary' continuousOn_const
      (fun _ _ ↦ hasDerivWithinAt_const _ _ c) (min_le_left _ _) hcont
      (fun t ht ↦ (hp t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))
      (fun t _ hct ↦ by rw [← hct]; exact mul_pos (pow_pos hc0 _) (pow_pos (by linarith) _))
  have hpos : ∀ t ∈ Set.Icc 0 T, 0 < p t := fun t ht ↦ hc0.trans_le (hlow t ht)
  -- So it is nondecreasing.
  have hmono : MonotoneOn p (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont
      (fun x hx ↦ (hp x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ mul_nonneg (pow_nonneg (hpos x (interior_subset hx)).le _) (sq_nonneg _))
  have hF := fun s (hs : s ∈ Set.Icc 0 T) ↦ hasDerivWithinAt_inv_pow hm (hpos s hs) (hp s hs)
  have hhalf : 1 / (1 / 2 : ℝ) ^ m / m = 2 ^ m / m := by
    rw [one_div_pow, one_div_one_div]
  refine ⟨fun t ht hpt ↦ ?_, fun t ht htT ↦ ?_⟩
  · rcases le_or_gt (1 / 2) (p 0) with h0 | h0
    · -- Starting at or above `1/2`: the bound is at most `0`.
      have : 1 / p 0 ^ m ≤ 2 ^ m := by
        rw [div_le_iff₀ (pow_pos hp0 _), ← mul_pow]
        exact one_le_pow₀ (by linarith)
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le).trans ht.1
    · -- A time `τ ≤ t` with `p τ = 1/2`; before it `1/(m p^m) + s` does not decrease.
      have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      obtain ⟨τ, hτ, hpτ⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub) ⟨h0.le, hpt⟩
      have hsubτ : Set.Icc 0 τ ⊆ Set.Icc 0 T := (Set.Icc_subset_Icc_right hτ.2).trans hsub
      have hH : MonotoneOn (fun s ↦ 1 / p s ^ m / m + s) (Set.Icc 0 τ) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
          (fun s hs ↦ (((hF s (hsubτ hs)).mono hsubτ).add
            (hasDerivAt_id s).hasDerivWithinAt).continuousWithinAt)
          (fun s hs ↦ (((hF s (hsubτ (interior_subset hs))).mono
            (interior_subset.trans hsubτ)).add (hasDerivAt_id s).hasDerivWithinAt))
          (fun s hs ↦ ?_)
        have hs' := interior_subset hs
        have h1 : p s ≤ 1 / 2 := hpτ ▸ hmono (hsubτ hs') (hsubτ ⟨hτ.1, le_rfl⟩) hs'.2
        have h2 := hpos s (hsubτ hs')
        nlinarith
      have := hH ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
      simp only [hpτ, hhalf, add_zero] at this
      rw [sub_div]
      linarith [hτ.2]
  · by_contra hlt
    push Not at hlt
    have h0 : p 0 ≤ p t := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    -- Below `1/2`, `1/(m p^m) + s/4` does not increase.
    have hG : AntitoneOn (fun s ↦ 1 / p s ^ m / m + s / 4) (Set.Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (((hF s (hsub hs)).mono hsub).add
          ((hasDerivAt_id s).div_const 4).hasDerivWithinAt).continuousWithinAt)
        (fun s hs ↦ (((hF s (hsub (interior_subset hs))).mono
          (interior_subset.trans hsub)).add ((hasDerivAt_id s).div_const 4).hasDerivWithinAt))
        (fun s hs ↦ ?_)
      have hs' := interior_subset hs
      have h1 : p s ≤ p t := hmono (hsub hs') ht hs'.2
      nlinarith
    have := hG ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [zero_div, add_zero] at this
    have hpt0 := hpos t ht
    -- So `1 / p t ^ m ≤ 2 ^ m`, that is `p t ≥ 1/2`.
    have key : 1 / p t ^ m ≤ 2 ^ m := by
      have h4 : 1 / p t ^ m / m ≤ 2 ^ m / m := by
        rw [mul_div_assoc, sub_div] at htT
        linarith
      exact (div_le_div_iff_of_pos_right hm0).1 h4
    rw [div_le_iff₀ (pow_pos hpt0 _), ← mul_pow] at key
    have : 1 ≤ 2 * p t := (one_le_pow_iff_of_nonneg (by positivity) (by omega)).1 key
    linarith

end MathlibExt.Analysis.ODE.SigmoidProductFlow
