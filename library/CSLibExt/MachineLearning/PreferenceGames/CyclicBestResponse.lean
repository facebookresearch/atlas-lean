/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
public import Cslib.Probability.PMF
import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Best-response self-play on three answers that beat each other in a cycle

Three answers $0, 1, 2$ are compared by the cyclic preference with a real weight $p$:
$P(k, k + 1) = p$, $P(k + 1, k) = 1 - p$ and $P(k, k) = 1/2$, where $k + 1$ is taken modulo $3$; for
$0 \le p \le 1$, $P(y, y')$ is the probability that the answer $y$ is preferred to the answer $y'$.
With the uniform reference policy $u$ and a temperature $\tau > 0$, self-play replaces a policy
$\pi$ by its exact regularized best response $T(\pi)$,
$T(\pi)(y) \propto \exp(\sum_{y'} \pi(y') P(y, y') / \tau)$, computed in one step for all three
answers at once. Let $d(\pi) = \sum_y (\pi(y) - 1/3)^2$ be the squared Euclidean distance from $\pi$
to the uniform policy, and $\tau^* = |2p - 1|/(2\sqrt 3)$. For $p \ne 1/2$, $T(\pi) = u$ exactly
when $\pi = u$. For $\tau > \tau^*$ there are a radius $r > 0$ and $0 \le c < 1$ such that every
policy $\pi$ with $d(\pi) \le r$ has $d(T^t(\pi)) \le c^t d(\pi)$ for every $t$. For
$0 < \tau < \tau^*$ there is a radius $r > 0$ such that $T$ sends every policy $\pi$ with
$0 < d(\pi) < r$ strictly farther from $u$, and for every start other than the uniform policy the
iterates do not converge to any vector. The case $\tau = \tau^*$ is left out.

* `cyclicPreference`, `cyclicPreference_add_swap`: the preference, and $P(y, y') + P(y', y) = 1$ for
  every real $p$.
* `bestResponse_eq_uniform_iff`: for real $p \ne 1/2$ and $\tau > 0$, $T(\pi) = u$ exactly when
  $\pi = u$.
* `exists_geometric_of_lt`: for real $p$ and $\tau > |2p - 1|/(2\sqrt 3)$, there are $r > 0$ and
  $0 \le c < 1$ such that $d(T^t(\pi)) \le c^t d(\pi)$ for every $t$ and every policy $\pi$ with
  $d(\pi) \le r$.
* `exists_lt_of_lt`: for real $p$ and $0 < \tau < |2p - 1|/(2\sqrt 3)$, there is $r > 0$ such that
  $d(T(\pi)) > d(\pi)$ for every policy $\pi$ with $0 < d(\pi) < r$.
* `not_tendsto_iterate`: for real $p$ and $0 < \tau < |2p - 1|/(2\sqrt 3)$, for every start other
  than the uniform policy, the iterates do not converge to any vector.

## References

* R. Munos et al., *Nash Learning from Human Feedback*, Proceedings of the 41st International
  Conference on Machine Learning, PMLR 235 (2024).
-/

@[expose] public section

open Filter Topology

namespace Cslib.MachineLearning.PreferenceGame.CyclicBestResponse

/-- **The cyclic preference among three answers.** For a real weight $p$, the preference on the
answers $0, 1, 2$ with $P(k, k) = 1/2$, $P(k, k + 1) = p$ and $P(k + 1, k) = 1 - p$, where $k + 1$
is taken modulo $3$. For $0 \le p \le 1$, $P(y, y')$ is the probability that the answer $y$ is
preferred to the answer $y'$; at $p = 1$ each answer is preferred to the next one with probability
$1$, and at $p = 1/2$ every weight is $1/2$.

Source: introduced here, as notation. -/
noncomputable def cyclicPreference (p : ℝ) (y y' : Fin 3) : ℝ :=
  if y' = y then 1 / 2 else if y' = y + 1 then p else 1 - p

/-- **The two weights of a pair of answers sum to 1.** For every real weight $p$ and answers
$y, y'$, the cyclic preference satisfies $P(y, y') + P(y', y) = 1$.

Source: derived here. -/
theorem cyclicPreference_add_swap (p : ℝ) (y y' : Fin 3) :
    cyclicPreference p y y' + cyclicPreference p y' y = 1 := by
  fin_cases y <;> fin_cases y' <;> norm_num [cyclicPreference]


/-! ### Three-answer softmax -/

-- The softmax of three reals of sum `0` is `1/3 + w/3` up to the sum of their squares.
private theorem abs_softmax3_sub_le (w : Fin 3 → ℝ) (hs : ∑ j, w j = 0)
    (hN : ∑ j, w j ^ 2 ≤ 1) (i : Fin 3) :
    |Real.softmax w i - 1 / 3 - w i / 3| ≤ ∑ j, w j ^ 2 := by
  set N := ∑ j, w j ^ 2 with hNdef
  have hw2 (j : Fin 3) : w j ^ 2 ≤ N :=
    Finset.single_le_sum (f := fun j ↦ w j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hw1 (j : Fin 3) : |w j| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 ((hw2 j).trans hN)
  set r : Fin 3 → ℝ := fun j ↦ Real.exp (w j) - 1 - w j
  have hr (j : Fin 3) : |r j| ≤ w j ^ 2 := Real.abs_exp_sub_one_sub_id_le (hw1 j)
  set R := ∑ j, r j
  have hR : |R| ≤ N := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hr j)
  have hsum : ∑ j, Real.exp (w j) = 3 + R := by
    have : ∀ j, Real.exp (w j) = 1 + w j + r j := fun j ↦ by simp [r]
    simp_rw [this, Finset.sum_add_distrib, hs]
    simp [R]
  have hpos : 2 ≤ ∑ j, Real.exp (w j) := by
    rw [hsum]; have := neg_abs_le R; linarith
  have key : Real.softmax w i - 1 / 3 - w i / 3 = (3 * r i - R - R * w i) / (3 * (3 + R)) := by
    unfold Real.softmax
    rw [hsum]
    have h3 : (3 + R) ≠ 0 := by rw [← hsum]; linarith
    have he : Real.exp (w i) = 1 + w i + r i := by simp [r]
    rw [he]
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by rw [← hsum]; linarith : (0 : ℝ) < 3 * (3 + R))]
  rw [div_le_iff₀ (by rw [← hsum]; linarith : (0 : ℝ) < 3 * (3 + R))]
  have h1 : |3 * r i - R - R * w i| ≤ 3 * N + N + N := by
    calc |3 * r i - R - R * w i| ≤ |3 * r i| + |R| + |R * w i| := by
          have := abs_sub (3 * r i - R) (R * w i)
          have := abs_sub (3 * r i) R
          linarith
      _ ≤ 3 * N + N + N := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have := mul_le_mul hR (hw1 i) (abs_nonneg _) (le_trans (abs_nonneg _) hR)
          linarith [hr i, hw2 i]
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have : 6 ≤ 3 * (3 + R) := by rw [← hsum]; linarith
  nlinarith

/-! ### The best response for the cyclic preference -/

-- The uniform policy on three answers.
local notation "unif3" => Cslib.Probability.PMF.uniformOfFintype (Fin 3)

-- The uniform policy gives each answer the probability `1/3`.
private theorem unif3_toReal (y : Fin 3) : (unif3 y).toReal = 1 / 3 := by
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

-- The uniform policy gives no answer the probability `0`.
private theorem unif3_ne_zero (y : Fin 3) : unif3 y ≠ 0 := by
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

-- The probabilities of a policy, as reals, sum to `1`.
private theorem sum_toReal (π : PMF (Fin 3)) : ∑ y, (π y).toReal = 1 := by
  have h := π.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ ↦ π.apply_ne_top y, h, ENNReal.toReal_one]

-- The preference of an answer against a policy, for the cyclic preference.
private theorem preferenceAgainst_cyclic (p : ℝ) (π : PMF (Fin 3)) (i : Fin 3) :
    preferenceAgainst (cyclicPreference p) π i =
      (π i).toReal / 2 + p * (π (i + 1)).toReal + (1 - p) * (π (i + 2)).toReal := by
  unfold preferenceAgainst
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [cyclicPreference] <;> ring

-- The deviations of a policy from `1/3`.
private noncomputable def dev (π : PMF (Fin 3)) (i : Fin 3) : ℝ := (π i).toReal - 1 / 3

-- The exponents of the best response, from the deviations `δ`.
private noncomputable def expo (a : ℝ) (δ : Fin 3 → ℝ) (i : Fin 3) : ℝ := a * (δ i / 2 + δ (i + 1))

-- The deviations from `1/3` sum to `0`.
private theorem sum_dev (π : PMF (Fin 3)) : ∑ i, dev π i = 0 := by
  have := sum_toReal π
  simp only [dev, Finset.sum_sub_distrib, this]
  simp

-- The best response is the softmax of the exponents.
private theorem toReal_bestResponse {p τ : ℝ} (hτ : 0 < τ) (π : PMF (Fin 3)) (i : Fin 3) :
    (bestResponse (cyclicPreference p) unif3 τ π i).toReal =
      Real.softmax (expo ((2 * p - 1) / τ) (dev π)) i := by
  rw [(bestResponse_spec unif3_ne_zero hτ π).2.1 i]
  simp only [unif3_toReal]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  have hshift : ∀ j, preferenceAgainst (cyclicPreference p) π j / τ =
      1 / (2 * τ) + expo ((2 * p - 1) / τ) (dev π) j := by
    intro j
    have hs := sum_toReal π
    rw [Fin.sum_univ_three] at hs
    have hnum : preferenceAgainst (cyclicPreference p) π j =
        1 / 2 + (2 * p - 1) * (dev π j / 2 + dev π (j + 1)) := by
      rw [preferenceAgainst_cyclic]
      simp only [dev]
      fin_cases j <;> simp <;> linear_combination (1 - p) * hs
    rw [hnum]
    simp only [expo]
    field_simp
  simp_rw [hshift]
  simp_rw [add_comm (1 / (2 * τ))]
  exact Real.softmax_add_const _ _ i

-- The best response as the softmax of the preferences, without normalizing the policy.
private theorem toReal_bestResponse_eq_softmax {p τ : ℝ} (hτ : 0 < τ) (π : PMF (Fin 3))
    (i : Fin 3) :
    (bestResponse (cyclicPreference p) unif3 τ π i).toReal =
      Real.softmax (fun j ↦ ((π j).toReal / 2 + p * (π (j + 1)).toReal +
        (1 - p) * (π (j + 2)).toReal) / τ) i := by
  rw [(bestResponse_spec unif3_ne_zero hτ π).2.1 i]
  simp only [unif3_toReal, preferenceAgainst_cyclic]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  rfl

-- The exponents sum to `0` when the deviations do.
private theorem sum_expo {a : ℝ} {δ : Fin 3 → ℝ} (hs : ∑ i, δ i = 0) : ∑ i, expo a δ i = 0 := by
  simp only [expo, Fin.sum_univ_three] at hs ⊢
  simp
  linear_combination (3 / 2 * a) * hs

-- The sum of the squares of the exponents.
private theorem sum_sq_expo {a : ℝ} {δ : Fin 3 → ℝ} (hs : ∑ i, δ i = 0) :
    ∑ i, expo a δ i ^ 2 = 3 / 4 * a ^ 2 * ∑ i, δ i ^ 2 := by
  simp only [expo, Fin.sum_univ_three] at hs ⊢
  simp only [Fin.isValue, zero_add, Fin.reduceAdd]
  have h2 : δ 2 = -δ 0 - δ 1 := by linarith
  rw [h2]
  ring

-- The upper bound on a sum of squares of sums.
private theorem sum_sq_add_le (x y : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    ∑ i, (x i + y i) ^ 2 ≤ (1 + l) * ∑ i, x i ^ 2 + (1 + 1 / l) * ∑ i, y i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : 0 ≤ (l * x i - y i) ^ 2 / l := by positivity
  have e : (l * x i - y i) ^ 2 / l = l * x i ^ 2 - 2 * x i * y i + y i ^ 2 / l := by
    field_simp; ring
  rw [e] at h
  have e2 : (1 + 1 / l) * y i ^ 2 = y i ^ 2 + y i ^ 2 / l := by field_simp
  rw [e2]
  nlinarith

-- The lower bound on a sum of squares of sums.
private theorem sum_sq_add_ge (x y : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) :
    (1 - l) * ∑ i, x i ^ 2 - 1 / l * ∑ i, y i ^ 2 ≤ ∑ i, (x i + y i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : 0 ≤ (l * x i + y i) ^ 2 / l := by positivity
  have e : (l * x i + y i) ^ 2 / l = l * x i ^ 2 + 2 * x i * y i + y i ^ 2 / l := by
    field_simp; ring
  rw [e] at h
  have e2 : 1 / l * y i ^ 2 = y i ^ 2 / l := by ring
  rw [e2]
  nlinarith [sq_nonneg (y i)]

-- The squared distance to the uniform policy after one step, written with the exponents and the
-- error terms of the softmax.
private theorem dist_bestResponse_eq {p τ : ℝ} (hτ : 0 < τ) (π : PMF (Fin 3)) :
    ∑ y, ((bestResponse (cyclicPreference p) unif3 τ π y).toReal - 1 / 3) ^ 2 =
      ∑ y, (expo ((2 * p - 1) / τ) (dev π) y / 3 +
        (Real.softmax (expo ((2 * p - 1) / τ) (dev π)) y - 1 / 3 -
          expo ((2 * p - 1) / τ) (dev π) y / 3)) ^ 2 := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_bestResponse hτ]
  ring

-- The sum of `(expo a δ i / 3) ^ 2` over the three answers.
private theorem sum_sq_div_three (a : ℝ) {δ : Fin 3 → ℝ} (hs : ∑ i, δ i = 0) :
    ∑ i, (expo a δ i / 3) ^ 2 = a ^ 2 / 12 * ∑ i, δ i ^ 2 := by
  have h := sum_sq_expo (a := a) hs
  simp_rw [div_pow]
  rw [← Finset.sum_div, h]
  ring

-- The upper bound on the squared distance after one step.
private theorem dist_bestResponse_le {p τ : ℝ} (hτ : 0 < τ) (π : PMF (Fin 3)) {l : ℝ}
    (hl : 0 < l)
    (hN : 3 / 4 * ((2 * p - 1) / τ) ^ 2 * ∑ y, ((π y).toReal - 1 / 3) ^ 2 ≤ 1) :
    ∑ y, ((bestResponse (cyclicPreference p) unif3 τ π y).toReal - 1 / 3) ^ 2 ≤
      (1 + l) * (((2 * p - 1) / τ) ^ 2 / 12 * ∑ y, ((π y).toReal - 1 / 3) ^ 2) +
        (1 + 1 / l) * (3 * (3 / 4 * ((2 * p - 1) / τ) ^ 2 *
          ∑ y, ((π y).toReal - 1 / 3) ^ 2) ^ 2) := by
  set a := (2 * p - 1) / τ
  have hs := sum_dev π
  have hw := sum_expo (a := a) hs
  have hNw : ∑ j, expo a (dev π) j ^ 2 ≤ 1 := by rw [sum_sq_expo hs]; exact hN
  rw [dist_bestResponse_eq hτ]
  refine (sum_sq_add_le _ _ hl).trans ?_
  rw [sum_sq_div_three a hs]
  have hR (y : Fin 3) := abs_softmax3_sub_le (expo a (dev π)) hw hNw y
  rw [sum_sq_expo hs] at hR
  have hsum : ∑ y, (Real.softmax (expo a (dev π)) y - 1 / 3 - expo a (dev π) y / 3) ^ 2 ≤
      3 * (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2 := by
    calc ∑ y, (Real.softmax (expo a (dev π)) y - 1 / 3 - expo a (dev π) y / 3) ^ 2
        ≤ ∑ _y : Fin 3, (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR y) 2
      _ = 3 * (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2 := by simp
  have : (1 + 1 / l) * ∑ y, (Real.softmax (expo a (dev π)) y - 1 / 3 - expo a (dev π) y / 3) ^ 2 ≤
      (1 + 1 / l) * (3 * (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  simp only [dev] at this ⊢
  linarith

-- The lower bound on the squared distance after one step.
private theorem dist_bestResponse_ge {p τ : ℝ} (hτ : 0 < τ) (π : PMF (Fin 3)) {l : ℝ}
    (hl : 0 < l)
    (hN : 3 / 4 * ((2 * p - 1) / τ) ^ 2 * ∑ y, ((π y).toReal - 1 / 3) ^ 2 ≤ 1) :
    (1 - l) * (((2 * p - 1) / τ) ^ 2 / 12 * ∑ y, ((π y).toReal - 1 / 3) ^ 2) -
        1 / l * (3 * (3 / 4 * ((2 * p - 1) / τ) ^ 2 *
          ∑ y, ((π y).toReal - 1 / 3) ^ 2) ^ 2) ≤
      ∑ y, ((bestResponse (cyclicPreference p) unif3 τ π y).toReal - 1 / 3) ^ 2 := by
  set a := (2 * p - 1) / τ
  have hs := sum_dev π
  have hw := sum_expo (a := a) hs
  have hNw : ∑ j, expo a (dev π) j ^ 2 ≤ 1 := by rw [sum_sq_expo hs]; exact hN
  rw [dist_bestResponse_eq hτ]
  refine le_trans ?_ (sum_sq_add_ge _ _ hl)
  rw [sum_sq_div_three a hs]
  have hR (y : Fin 3) := abs_softmax3_sub_le (expo a (dev π)) hw hNw y
  rw [sum_sq_expo hs] at hR
  have hsum : ∑ y, (Real.softmax (expo a (dev π)) y - 1 / 3 - expo a (dev π) y / 3) ^ 2 ≤
      3 * (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2 := by
    calc ∑ y, (Real.softmax (expo a (dev π)) y - 1 / 3 - expo a (dev π) y / 3) ^ 2
        ≤ ∑ _y : Fin 3, (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR y) 2
      _ = 3 * (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2 := by simp
  have : 1 / l * ∑ y, (Real.softmax (expo a (dev π)) y - 1 / 3 - expo a (dev π) y / 3) ^ 2 ≤
      1 / l * (3 * (3 / 4 * a ^ 2 * ∑ y, dev π y ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  simp only [dev] at this ⊢
  linarith

-- The squared ratio `(2p - 1)² / (12 τ²)` below `1`.
private theorem sq_div_lt_one {p τ : ℝ} (hτ : |2 * p - 1| / (2 * Real.sqrt 3) < τ) :
    0 < τ ∧ ((2 * p - 1) / τ) ^ 2 / 12 < 1 := by
  have h3 : 0 < 2 * Real.sqrt 3 := by positivity
  have hτ0 : 0 < τ := lt_of_le_of_lt (by positivity) hτ
  refine ⟨hτ0, ?_⟩
  rw [div_lt_iff₀ h3] at hτ
  have hsq : |2 * p - 1| ^ 2 < (τ * (2 * Real.sqrt 3)) ^ 2 :=
    pow_lt_pow_left₀ hτ (abs_nonneg _) two_ne_zero
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  rw [div_pow, div_div, div_lt_one (by positivity)]
  linarith

-- The squared ratio `(2p - 1)² / (12 τ²)` above `1`.
private theorem one_lt_sq_div {p τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < |2 * p - 1| / (2 * Real.sqrt 3)) :
    1 < ((2 * p - 1) / τ) ^ 2 / 12 := by
  have h3 : 0 < 2 * Real.sqrt 3 := by positivity
  rw [lt_div_iff₀ h3] at hτ
  have hsq : (τ * (2 * Real.sqrt 3)) ^ 2 < |2 * p - 1| ^ 2 :=
    pow_lt_pow_left₀ hτ (by positivity) two_ne_zero
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  rw [div_pow, div_div, one_lt_div (by positivity)]
  linarith

-- A policy with every probability `1/3` is the uniform policy.
private theorem eq_unif3_of_toReal {π : PMF (Fin 3)} (h : ∀ y, (π y).toReal = 1 / 3) :
    π = unif3 :=
  PMF.ext fun y ↦ (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (by rw [h, unif3_toReal])

/-- **For the cyclic preference among three answers with real weight $p \ne 1/2$, a preference
probability for $0 \le p \le 1$, the uniform reference and a temperature $\tau > 0$, the exact
regularized best response to a policy is the uniform policy exactly when the policy is uniform.**
Let $T(\pi)$ be the exact regularized best response to the policy $\pi$ for the cyclic preference
with weight $p$, the uniform reference $u$ and the temperature $\tau$, computed in one step for all
three answers at once: $T(\pi)(y) \propto \exp(\sum_{y'} \pi(y') P(y, y') / \tau)$. Then
$T(\pi) = u$ if and only if $\pi = u$.

Source: derived here. For $0 \le p \le 1$ and $\tau > 0$, the regularized best response is that of
R. Munos et al., *Nash Learning from Human Feedback*, Proceedings of the 41st International
Conference on Machine Learning, PMLR 235 (2024). The same formula is used for other real weights. -/
theorem bestResponse_eq_uniform_iff {p τ : ℝ} (hp : p ≠ 1 / 2) (hτ : 0 < τ) (π : PMF (Fin 3)) :
    bestResponse (cyclicPreference p) (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) τ π =
        Cslib.Probability.PMF.uniformOfFintype (Fin 3) ↔
      π = Cslib.Probability.PMF.uniformOfFintype (Fin 3) := by
  set a := (2 * p - 1) / τ
  constructor
  · intro hT
    have ha : a ≠ 0 := div_ne_zero (fun h ↦ hp (by linarith)) hτ.ne'
    set w := expo a (dev π)
    have hpos : 0 < ∑ j, Real.exp (w j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have he (i : Fin 3) : Real.exp (w i) = (∑ j, Real.exp (w j)) / 3 := by
      have h := toReal_bestResponse (p := p) hτ π i
      rw [hT, unif3_toReal] at h
      unfold Real.softmax at h
      field_simp at h ⊢
      linarith
    have h01 : w 0 = w 1 := Real.exp_injective (by rw [he 0, he 1])
    have h12 : w 1 = w 2 := Real.exp_injective (by rw [he 1, he 2])
    have hs := sum_expo (a := a) (sum_dev π)
    rw [Fin.sum_univ_three] at hs
    have hw0 : ∀ i, w i = 0 := by
      intro i
      fin_cases i <;> simp <;> linarith
    have hsq := sum_sq_expo (a := a) (sum_dev π)
    have hz : ∑ i, expo a (dev π) i ^ 2 = 0 := by simp [w] at hw0; simp [hw0]
    rw [hz] at hsq
    have ha2 : 0 < 3 / 4 * a ^ 2 := by positivity
    have hd : ∑ i, dev π i ^ 2 = 0 := (mul_eq_zero.mp hsq.symm).resolve_left ha2.ne'
    have hdi (i : Fin 3) : dev π i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (dev π j))).1 hd i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact eq_unif3_of_toReal fun y ↦ by have := hdi y; simp only [dev] at this; linarith
  · rintro rfl
    apply eq_unif3_of_toReal
    intro y
    rw [toReal_bestResponse hτ]
    have hd : dev unif3 = fun _ ↦ 0 := funext fun i ↦ by simp [dev]
    rw [hd]
    simp [Real.softmax, expo]

/-- **For the cyclic preference among three answers with real weight $p$, a preference probability
for $0 \le p \le 1$, the uniform reference and a temperature $\tau > |2p - 1|/(2\sqrt 3)$, there are
a radius $r > 0$ and $0 \le c < 1$ such that self-play by the exact regularized best response, from
every policy at squared Euclidean distance at most $r$ from the uniform policy, is at squared
distance at most $c^t$ times the initial one after $t$ steps.** Let $T(\pi)$ be the exact
regularized best response to the policy $\pi$ for the cyclic preference with weight $p$, the uniform
reference $u$ and the temperature $\tau$, computed in one step for all three answers at once:
$T(\pi)(y) \propto \exp(\sum_{y'} \pi(y') P(y, y') / \tau)$. Let $d(\pi) = \sum_y (\pi(y) - 1/3)^2$
be the squared Euclidean distance from $\pi$ to the uniform policy. If $\tau > |2p - 1|/(2\sqrt 3)$,
there are $r > 0$ and $0 \le c < 1$ such that every policy $\pi$ with $d(\pi) \le r$ satisfies
$d(T^t(\pi)) \le c^t\, d(\pi)$ for every $t \ge 0$. The weight $p = 1/2$ is allowed.

Source: derived here. For $0 \le p \le 1$ and $\tau > 0$, the regularized best response is that of
R. Munos et al., *Nash Learning from Human Feedback*, Proceedings of the 41st International
Conference on Machine Learning, PMLR 235 (2024). The same formula is used for other real weights. -/
theorem exists_geometric_of_lt {p τ : ℝ} (hτ : |2 * p - 1| / (2 * Real.sqrt 3) < τ) :
    ∃ r > 0, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ π : PMF (Fin 3),
      ∑ y, ((π y).toReal - 1 / 3) ^ 2 ≤ r → ∀ t : ℕ,
        ∑ y, (((bestResponse (cyclicPreference p)
          (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) τ)^[t] π y).toReal - 1 / 3) ^ 2 ≤
          c ^ t * ∑ y, ((π y).toReal - 1 / 3) ^ 2 := by
  obtain ⟨hτ0, hρ⟩ := sq_div_lt_one hτ
  set ρ := ((2 * p - 1) / τ) ^ 2 / 12 with hρdef
  set A := 3 / 4 * ((2 * p - 1) / τ) ^ 2 with hA
  have hρ0 : 0 ≤ ρ := by positivity
  have hA0 : 0 ≤ A := by positivity
  set l := (1 - ρ) / 2 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  set K := (1 + 1 / l) * (3 * A ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set r := min (1 / (A + 1)) ((1 - ρ) / (4 * (K + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hrA : A * r ≤ 1 := by
    have := min_le_left (1 / (A + 1)) ((1 - ρ) / (4 * (K + 1)))
    calc A * r ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left this hA0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hrK : K * r ≤ (1 - ρ) / 4 := by
    have := min_le_right (1 / (A + 1)) ((1 - ρ) / (4 * (K + 1)))
    calc K * r ≤ K * ((1 - ρ) / (4 * (K + 1))) := mul_le_mul_of_nonneg_left this hK0
      _ ≤ (1 - ρ) / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  refine ⟨r, hr0, (3 + ρ) / 4, by positivity, by linarith, ?_⟩
  have step (σ : PMF (Fin 3)) (hσ : ∑ y, ((σ y).toReal - 1 / 3) ^ 2 ≤ r) :
      ∑ y, ((bestResponse (cyclicPreference p) unif3 τ σ y).toReal - 1 / 3) ^ 2 ≤
        (3 + ρ) / 4 * ∑ y, ((σ y).toReal - 1 / 3) ^ 2 := by
    set S := ∑ y, ((σ y).toReal - 1 / 3) ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have hN : A * S ≤ 1 := (mul_le_mul_of_nonneg_left hσ hA0).trans hrA
    have h := dist_bestResponse_le hτ0 σ hl0 (by rw [← hA, ← hSdef]; exact hN)
    rw [← hρdef, ← hA, ← hSdef] at h
    have h1 : (1 + l) * (ρ * S) ≤ (1 + ρ) / 2 * S := by
      have : (1 + l) * ρ ≤ (1 + ρ) / 2 := by rw [hl]; nlinarith
      nlinarith
    have h2 : (1 + 1 / l) * (3 * (A * S) ^ 2) = K * S * S := by rw [hK]; ring
    have h3 : K * S * S ≤ (1 - ρ) / 4 * S :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hσ hK0).trans hrK) hS0
    linarith
  intro π hπ t
  induction t with
  | zero => simp
  | succ t ih =>
    have hc0 : 0 ≤ (3 + ρ) / 4 := by positivity
    have hc1 : (3 + ρ) / 4 ≤ 1 := by linarith
    have hpow : ((3 + ρ) / 4) ^ t ≤ 1 := pow_le_one₀ hc0 hc1
    have hS0 : 0 ≤ ∑ y, ((π y).toReal - 1 / 3) ^ 2 := Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have hin : ∑ y, (((bestResponse (cyclicPreference p) unif3 τ)^[t] π y).toReal - 1 / 3) ^ 2 ≤
        r := ih.trans ((mul_le_of_le_one_left hS0 hpow).trans hπ)
    rw [Function.iterate_succ_apply']
    calc _ ≤ (3 + ρ) / 4 * ∑ y, (((bestResponse (cyclicPreference p) unif3 τ)^[t] π y).toReal -
          1 / 3) ^ 2 := step _ hin
      _ ≤ (3 + ρ) / 4 * (((3 + ρ) / 4) ^ t * ∑ y, ((π y).toReal - 1 / 3) ^ 2) :=
          mul_le_mul_of_nonneg_left ih hc0
      _ = ((3 + ρ) / 4) ^ (t + 1) * ∑ y, ((π y).toReal - 1 / 3) ^ 2 := by ring

/-- **For the cyclic preference among three answers with real weight $p$, a preference probability
for $0 \le p \le 1$, the uniform reference and a temperature $0 < \tau < |2p - 1|/(2\sqrt 3)$, there
is a radius $r > 0$ such that the exact regularized best response sends every policy at positive
squared Euclidean distance less than $r$ from the uniform policy strictly farther from it.** Let
$T(\pi)$ be the exact regularized best response to the policy $\pi$ for the cyclic preference with
weight $p$, the uniform reference $u$ and the temperature $\tau$, computed in one step for all three
answers at once: $T(\pi)(y) \propto \exp(\sum_{y'} \pi(y') P(y, y') / \tau)$. Let
$d(\pi) = \sum_y (\pi(y) - 1/3)^2$ be the squared Euclidean distance from $\pi$ to the uniform
policy. If $0 < \tau < |2p - 1|/(2\sqrt 3)$, which forces $p \ne 1/2$, there is $r > 0$ such that
every policy $\pi$ with $0 < d(\pi) < r$ satisfies $d(T(\pi)) > d(\pi)$.

Source: derived here. For $0 \le p \le 1$ and $\tau > 0$, the regularized best response is that of
R. Munos et al., *Nash Learning from Human Feedback*, Proceedings of the 41st International
Conference on Machine Learning, PMLR 235 (2024). The same formula is used for other real weights. -/
theorem exists_lt_of_lt {p τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < |2 * p - 1| / (2 * Real.sqrt 3)) :
    ∃ r > 0, ∀ π : PMF (Fin 3), 0 < ∑ y, ((π y).toReal - 1 / 3) ^ 2 →
      ∑ y, ((π y).toReal - 1 / 3) ^ 2 < r →
        ∑ y, ((π y).toReal - 1 / 3) ^ 2 <
          ∑ y, ((bestResponse (cyclicPreference p)
            (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) τ π y).toReal - 1 / 3) ^ 2 := by
  have hρ := one_lt_sq_div hτ0 hτ
  set ρ := ((2 * p - 1) / τ) ^ 2 / 12 with hρdef
  set A := 3 / 4 * ((2 * p - 1) / τ) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set l := (ρ - 1) / (2 * ρ) with hl
  have hl0 : 0 < l := div_pos (by linarith) (by linarith)
  set K := 1 / l * (3 * A ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set r := min (1 / (A + 1)) ((ρ - 1) / (4 * (K + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hrA : A * r ≤ 1 := by
    have := min_le_left (1 / (A + 1)) ((ρ - 1) / (4 * (K + 1)))
    calc A * r ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left this hA0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hrK : K * r ≤ (ρ - 1) / 4 := by
    have := min_le_right (1 / (A + 1)) ((ρ - 1) / (4 * (K + 1)))
    calc K * r ≤ K * ((ρ - 1) / (4 * (K + 1))) := mul_le_mul_of_nonneg_left this hK0
      _ ≤ (ρ - 1) / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  refine ⟨r, hr0, fun π hpos hlt ↦ ?_⟩
  set S := ∑ y, ((π y).toReal - 1 / 3) ^ 2 with hSdef
  have hN : A * S ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hA0).trans hrA
  have h := dist_bestResponse_ge hτ0 π hl0 (by rw [← hA, ← hSdef]; exact hN)
  rw [← hρdef, ← hA, ← hSdef] at h
  have h1 : (1 - l) * (ρ * S) = (ρ + 1) / 2 * S := by
    rw [hl]; field_simp; ring
  have h2 : 1 / l * (3 * (A * S) ^ 2) = K * S * S := by rw [hK]; ring
  have h3 : K * S * S ≤ (ρ - 1) / 4 * S :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlt.le hK0).trans hrK) hpos.le
  nlinarith

/-- **For the cyclic preference among three answers with real weight $p$, a preference probability
for $0 \le p \le 1$, the uniform reference and a temperature $0 < \tau < |2p - 1|/(2\sqrt 3)$, for
every start other than the uniform policy, the iterates of self-play by the exact regularized best
response do not converge to any vector.** Let $T(\pi)$ be the exact regularized best response to the
policy $\pi$ for the cyclic preference with weight $p$, the uniform reference $u$ and the
temperature $\tau$, computed in one step for all three answers at once:
$T(\pi)(y) \propto \exp(\sum_{y'} \pi(y') P(y, y') / \tau)$. If $0 < \tau < |2p - 1|/(2\sqrt 3)$ and
$\pi$ is a policy other than the uniform policy $u$, then for no vector $L$ of three reals do the
probabilities $T^t(\pi)(y)$ tend to $L(y)$ for every answer $y$ as $t \to \infty$.

Source: the nonconvergence result is derived here. For $0\le p\le1$ and $\tau>0$, the best response
and the uniqueness of the regularized equilibrium are from R. Munos et al., *Nash Learning from
Human Feedback*, Proceedings of the 41st International Conference on Machine Learning, PMLR 235
(2024). The same response formula is used for other real weights, and its unique fixed point uses
only the constant-sum identity. -/
theorem not_tendsto_iterate {p τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < |2 * p - 1| / (2 * Real.sqrt 3))
    {π : PMF (Fin 3)} (hπ : π ≠ Cslib.Probability.PMF.uniformOfFintype (Fin 3)) (L : Fin 3 → ℝ) :
    ¬ ∀ y, Tendsto (fun t : ℕ ↦ (((bestResponse (cyclicPreference p)
      (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) τ)^[t] π) y).toReal) atTop (𝓝 (L y)) := by
  set T := bestResponse (cyclicPreference p) unif3 τ with hT
  intro hlim
  have hp : p ≠ 1 / 2 := by
    intro h
    rw [h] at hτ
    norm_num at hτ
    linarith
  set F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x i ↦
    Real.softmax (fun j ↦ (x j / 2 + p * x (j + 1) + (1 - p) * x (j + 2)) / τ) i with hFdef
  have hF (σ : PMF (Fin 3)) (i : Fin 3) : (T σ i).toReal = F (fun y ↦ (σ y).toReal) i :=
    toReal_bestResponse_eq_softmax hτ0 σ i
  have hcont (i : Fin 3) : Continuous fun x : Fin 3 → ℝ ↦ F x i := by
    simp only [hFdef, Real.softmax]
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  set xs : ℕ → Fin 3 → ℝ := fun t y ↦ ((T^[t] π) y).toReal with hxs
  have hvec : Tendsto xs atTop (𝓝 L) := tendsto_pi_nhds.2 hlim
  have hFL (i : Fin 3) : F L i = L i := by
    have h1 : Tendsto (fun t ↦ F (xs t) i) atTop (𝓝 (F L i)) := ((hcont i).tendsto L).comp hvec
    have h2 : Tendsto (fun t ↦ xs (t + 1) i) atTop (𝓝 (L i)) :=
      (tendsto_add_atTop_iff_nat 1).2 (hlim i)
    have h3 : (fun t ↦ xs (t + 1) i) = fun t ↦ F (xs t) i := by
      funext t
      simp only [hxs]
      rw [Function.iterate_succ_apply', hF]
    rw [h3] at h2
    exact tendsto_nhds_unique h1 h2
  have hL0 (y : Fin 3) : 0 ≤ L y := ge_of_tendsto' (hlim y) fun t ↦ ENNReal.toReal_nonneg
  have hL1 : ∑ y, L y = 1 := by
    have h := tendsto_finsetSum Finset.univ fun y _ ↦ hlim y
    have hc : (fun t ↦ ∑ y, ((T^[t] π) y).toReal) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ sum_toReal _
    rw [hc] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  let σ : PMF (Fin 3) := PMF.ofFintype (fun y ↦ ENNReal.ofReal (L y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hL0 y, hL1, ENNReal.ofReal_one])
  have hσ (y : Fin 3) : (σ y).toReal = L y := by
    simp [σ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hL0 y)]
  have hσfun : (fun y ↦ (σ y).toReal) = L := funext hσ
  have hTσ : T σ = σ := PMF.ext fun y ↦ (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (by rw [hF, hσfun, hFL, hσ])
  obtain ⟨πs, -, -, -, huniq, -, -⟩ :=
    exists_nashEquilibrium (cyclicPreference_add_swap p) unif3_ne_zero hτ0
  have hTu : T unif3 = unif3 := (bestResponse_eq_uniform_iff hp hτ0 unif3).2 rfl
  have hσu : σ = unif3 := ((huniq σ).1 hTσ).trans ((huniq unif3).1 hTu).symm
  have hLu (y : Fin 3) : L y = 1 / 3 := by rw [← hσ y, hσu, unif3_toReal]
  set S : ℕ → ℝ := fun t ↦ ∑ y, (xs t y - 1 / 3) ^ 2 with hSdef
  have hS : Tendsto S atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun y _ ↦ ((hlim y).sub_const (1 / 3)).pow 2
    have e : S = fun t ↦ ∑ y, (((T^[t] π) y).toReal - 1 / 3) ^ 2 := rfl
    rw [e]
    simpa [hLu] using h
  have hne (t : ℕ) : T^[t] π ≠ unif3 := by
    induction t with
    | zero => simpa using hπ
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact fun h ↦ ih ((bestResponse_eq_uniform_iff hp hτ0 _).1 h)
  have hSpos (t : ℕ) : 0 < S t := by
    rcases (Finset.sum_nonneg (fun y _ ↦ sq_nonneg (xs t y - 1 / 3))).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne t
      apply eq_unif3_of_toReal
      intro y
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (xs t j - 1 / 3))).1
        h.symm y (Finset.mem_univ _)
      have h1 := pow_eq_zero_iff two_ne_zero |>.1 h0
      simp only [hxs] at h1
      linarith
  obtain ⟨r, hr, hrep⟩ := exists_lt_of_lt hτ0 hτ
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 ((tendsto_order.1 hS).2 r hr)
  have hmono : ∀ t, t0 ≤ t → S t0 ≤ S t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have h := hrep (T^[t] π) (hSpos t) (ht0 t ht)
      have e : S (t + 1) = ∑ y, ((T (T^[t] π) y).toReal - 1 / 3) ^ 2 := by
        simp only [hSdef, hxs]
        rw [Function.iterate_succ_apply']
      have e' : S t = ∑ y, (((T^[t] π) y).toReal - 1 / 3) ^ 2 := rfl
      linarith
  obtain ⟨t1, ht1⟩ := eventually_atTop.1 ((tendsto_order.1 hS).2 (S t0) (hSpos t0))
  have h1 := hmono (max t0 t1) (le_max_left _ _)
  have h2 := ht1 (max t0 t1) (le_max_right _ _)
  linarith

end Cslib.MachineLearning.PreferenceGame.CyclicBestResponse
