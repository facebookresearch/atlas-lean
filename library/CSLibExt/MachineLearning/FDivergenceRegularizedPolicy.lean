/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FDivergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The f-divergence-regularized optimal policy

Let $q$ be a reference distribution charging every response of a finite set $Y$, $r$ a reward,
$\beta > 0$ and $f$ a convex function. The f-divergence-regularized reward of a distribution
$\pi$ on $Y$ is $\sum_y \pi(y) r(y) - \beta D_f(\pi \,\|\, q)$, with
$D_f(\pi \,\|\, q) = \sum_y q(y) f(\pi(y) / q(y))$. A distribution $\pi^*(y) = q(y) t(y)$ is a
maximizer as soon as, for a normalizing constant $\lambda$ and every $y$,
$(r(y) - \lambda) / \beta$ is the slope of a supporting line of $f$ at $t(y)$; so $t(y)$ inverts
the derivative of $f$ where $f$ is differentiable, and is $0$ where the slope lies below the
slopes of $f$. It is the only maximizer when $f$ is strictly convex. The cases $f(t) = -\log t$
(the policy $q \beta / (\lambda - r)$) and $f(t) = (t - 1)^2$ (the policy
$q \max(0, 1 + (r - \lambda) / (2 \beta))$, which can vanish) follow, with unique maximizers.

## Implementation notes

Distributions are real vectors that are nonnegative and sum to one. As $f$ is real-valued and the
natural logarithm gives $-\log 0 = 0$, the case $f(t) = -\log t$ is treated over distributions
charging every response.

## References

* C. Wang, Y. Jiang, C. Yang, H. Liu and Y. Chen, *Beyond Reverse KL: Generalizing Direct
  Preference Optimization with Diverse Divergence Constraints*, International Conference on
  Learning Representations, 2024 (not read; unverified), as background.
* J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko, I. Antonoglou and R. Munos,
  *Monte-Carlo Tree Search as Regularized Policy Optimization*, International Conference on
  Machine Learning, 2020 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.MachineLearning.FDivergenceRegularized

open MathlibExt.InformationTheory.FDivergence Finset

variable {Y : Type*} [Fintype Y]

-- A supporting line of a strictly convex function touches it at one point only.
private theorem add_mul_sub_lt {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictConvexOn ℝ D f) {t u : ℝ}
    (ht : t ∈ D) (htan : ∀ s ∈ D, f t + u * (s - t) ≤ f s) {s : ℝ} (hs : s ∈ D) (hst : s ≠ t) :
    f t + u * (s - t) < f s := by
  have hm := hf.1 hs ht (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h1 := hf.2 hs ht hst (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h2 := htan _ hm
  simp only [smul_eq_mul] at h1 h2
  have e : u * (1 / 2 * s + 1 / 2 * t - t) = 1 / 2 * (u * (s - t)) := by ring
  rw [e] at h2
  linarith

/-- **Maximizer of the f-divergence-regularized reward.** Let $Y$ be a finite set, $D$ a set of
reals, $f$ a real function, $\beta > 0$, $q$ a vector with $q(y) > 0$ for every $y$, and $r$ a
reward. Let $t$ be a vector with values in $D$ such that $\pi^*(y) = q(y) t(y)$ sums to $1$, and
let $\lambda$ be a real number such that, for every $y$, $u(y) = (r(y) - \lambda) / \beta$ is the
slope of a supporting line of $f$ on $D$ at $t(y)$: $f(t(y)) + u(y) (s - t(y)) \le f(s)$ for every
$s \in D$. Then for every vector $\pi$ summing to $1$ with $\pi(y) / q(y) \in D$ for every $y$,

$$\sum_{y \in Y} \pi(y) r(y) - \beta D_f(\pi \,\|\, q) \le
  \sum_{y \in Y} \pi^*(y) r(y) - \beta D_f(\pi^* \,\|\, q),$$

where $D_f(\pi \,\|\, q) = \sum_y q(y) f(\pi(y) / q(y))$. If moreover $f$ is strictly convex on
$D$, equality holds only for $\pi = \pi^*$.

Source: derived here. Background: C. Wang, Y. Jiang, C. Yang, H. Liu and Y. Chen, *Beyond Reverse
KL: Generalizing Direct Preference Optimization with Diverse Divergence Constraints*, International
Conference on Learning Representations, 2024 (not read; unverified). -/
theorem sum_mul_sub_fDiv_le {f : ℝ → ℝ} {D : Set ℝ} {q r t : Y → ℝ} {β c : ℝ} (hβ : 0 < β)
    (hq : ∀ y, 0 < q y) (htD : ∀ y, t y ∈ D) (ht1 : ∑ y, q y * t y = 1)
    (htan : ∀ y, ∀ s ∈ D, f (t y) + (r y - c) / β * (s - t y) ≤ f s)
    {π : Y → ℝ} (hπD : ∀ y, π y / q y ∈ D) (hπ1 : ∑ y, π y = 1) :
    ∑ y, π y * r y - β * fDiv f π q ≤
        ∑ y, q y * t y * r y - β * fDiv f (fun y => q y * t y) q ∧
      (StrictConvexOn ℝ D f → ∑ y, π y * r y - β * fDiv f π q =
        ∑ y, q y * t y * r y - β * fDiv f (fun y => q y * t y) q → π = fun y => q y * t y) := by
  -- The gap is `β` times a sum of nonnegative gaps to the supporting lines.
  set e : Y → ℝ := fun y => f (π y / q y) - (f (t y) + (r y - c) / β * (π y / q y - t y))
  have he : ∀ y, 0 ≤ e y := fun y => sub_nonneg.2 (htan y _ (hπD y))
  have hgap : (∑ y, q y * t y * r y - β * fDiv f (fun y => q y * t y) q) -
      (∑ y, π y * r y - β * fDiv f π q) = β * ∑ y, q y * e y := by
    have hterm : ∀ y, β * (q y * e y) = (q y * t y * r y - β * (q y * f (q y * t y / q y))) -
        (π y * r y - β * (q y * f (π y / q y))) + c * (π y - q y * t y) := fun y => by
      have hqy := (hq y).ne'
      simp only [e, mul_div_cancel_left₀ _ hqy]
      field_simp
      ring
    have h1 : ∑ y, (π y - q y * t y) = 0 := by rw [sum_sub_distrib, hπ1, ht1, sub_self]
    have hA : ∑ y, β * (q y * e y) =
        (∑ y, q y * t y * r y - β * ∑ y, q y * f (q y * t y / q y)) -
          (∑ y, π y * r y - β * ∑ y, q y * f (π y / q y)) + c * ∑ y, (π y - q y * t y) := by
      rw [sum_congr rfl fun y _ => hterm y]
      simp only [sum_add_distrib, sum_sub_distrib, mul_sum, mul_sub]
    rw [h1, mul_zero, add_zero, ← mul_sum] at hA
    simp only [fDiv]
    linarith
  have hnn : 0 ≤ β * ∑ y, q y * e y :=
    mul_nonneg hβ.le (sum_nonneg fun y _ => mul_nonneg (hq y).le (he y))
  refine ⟨by linarith, fun hf heq => funext fun y => ?_⟩
  -- Equality forces every gap to vanish, hence `π(y) / q(y) = t(y)`.
  have hsum : ∑ y, q y * e y = 0 := by
    have := hgap
    rw [heq, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hβ.ne'
  have hy := (sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hq y).le (he y)).1 hsum y
    (mem_univ y)
  have hey : e y = 0 := (mul_eq_zero.1 hy).resolve_left (hq y).ne'
  by_contra hne
  have hst : π y / q y ≠ t y := fun h => hne (by rw [← h, mul_div_cancel₀ _ (hq y).ne'])
  have := add_mul_sub_lt hf (htD y) (htan y) (hπD y) hst
  simp only [e] at hey
  linarith

/-! ### Three divergences -/

-- Supporting lines of `t ↦ -log t` on `(0, ∞)`: at `t > 0` the slope is `-1 / t`.
private theorem neg_log_add_le {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    -Real.log t + -t⁻¹ * (s - t) ≤ -Real.log s := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [Real.log_div hs.ne' ht.ne'] at h
  have e : -t⁻¹ * (s - t) = -(s / t - 1) := by
    field_simp
  rw [e]
  linarith

-- Supporting lines of `t ↦ (t - 1)²` on `[0, ∞)`: at `max 0 (1 + u / 2)` the slope is `u`.
private theorem sq_sub_one_add_le (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (max 0 (1 + u / 2) - 1) ^ 2 + u * (s - max 0 (1 + u / 2)) ≤ (s - 1) ^ 2 := by
  rcases le_total (1 + u / 2) 0 with h | h
  · rw [max_eq_left h]
    nlinarith [mul_nonneg hs (show (0 : ℝ) ≤ -(1 + u / 2) by linarith), sq_nonneg s]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (s - (1 + u / 2))]

-- `t ↦ (t - 1)²` is strictly convex on `[0, ∞)`.
private theorem strictConvexOn_sq_sub_one :
    StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ => (t - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  have h : 0 < a * (1 - a) * (x - y) ^ 2 := mul_pos (mul_pos ha hb) (by positivity)
  nlinarith [h]

/-- **The reversed Kullback–Leibler case.** Let $Y$ be a nonempty finite set, $q$ a distribution
on $Y$ with $q(y) > 0$ for every $y$, $r$ a reward and $\beta > 0$, and let $f(t) = -\log t$.
There is a real number $\lambda > \max_y r(y)$ with $\sum_y q(y) \beta / (\lambda - r(y)) = 1$.
For every such $\lambda$, the distribution $\pi^*(y) = q(y) \beta / (\lambda - r(y))$ satisfies,
for every vector $\pi$ with $\pi(y) > 0$ for every $y$ and summing to $1$,

$$\sum_{y \in Y} \pi(y) r(y) - \beta D_f(\pi \,\|\, q) \le
  \sum_{y \in Y} \pi^*(y) r(y) - \beta D_f(\pi^* \,\|\, q),$$

with equality only for $\pi = \pi^*$.

Source: derived here. Background: J.-B. Grill, F. Altché, Y. Tang, T. Hubert, M. Valko,
I. Antonoglou and R. Munos, *Monte-Carlo Tree Search as Regularized Policy Optimization*,
International Conference on Machine Learning, 2020 (not read; unverified). -/
theorem sum_mul_sub_fDiv_neg_log_le [Nonempty Y] {q r : Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    (∃ c, (∀ y, r y < c) ∧ ∑ y, q y * (β / (c - r y)) = 1) ∧
      ∀ c, (∀ y, r y < c) → ∑ y, q y * (β / (c - r y)) = 1 →
        ∀ π : Y → ℝ, (∀ y, 0 < π y) → ∑ y, π y = 1 →
          (∑ y, π y * r y - β * fDiv (fun t => -Real.log t) π q ≤
            ∑ y, q y * (β / (c - r y)) * r y -
              β * fDiv (fun t => -Real.log t) (fun y => q y * (β / (c - r y))) q) ∧
          (∑ y, π y * r y - β * fDiv (fun t => -Real.log t) π q =
            ∑ y, q y * (β / (c - r y)) * r y -
              β * fDiv (fun t => -Real.log t) (fun y => q y * (β / (c - r y))) q →
            π = fun y => q y * (β / (c - r y))) := by
  have htan : ∀ c, (∀ y, r y < c) → ∀ y, ∀ s ∈ Set.Ioi (0 : ℝ),
      -Real.log (β / (c - r y)) + (r y - c) / β * (s - β / (c - r y)) ≤ -Real.log s := by
    intro c hc y s hs
    have hu : (r y - c) / β = -(β / (c - r y))⁻¹ := by
      rw [inv_div]
      ring
    rw [hu]
    exact neg_log_add_le (div_pos hβ (sub_pos.2 (hc y))) hs
  refine ⟨?_, fun c hc h1 π hπ hπ1 => ?_⟩
  · obtain ⟨m, -, hm⟩ := exists_max_image univ r univ_nonempty
    have hqm : q m ≤ 1 := hq1 ▸ single_le_sum (fun y _ => (hq y).le) (mem_univ m)
    have hle : r m + β * q m ≤ r m + β := by nlinarith
    have hpos : ∀ c ∈ Set.Icc (r m + β * q m) (r m + β), ∀ y, 0 < c - r y := fun c hc y => by
      have := hm y (mem_univ y)
      have := mul_pos hβ (hq m)
      linarith [hc.1]
    have hcont : ContinuousOn (fun c => ∑ y, q y * (β / (c - r y)))
        (Set.Icc (r m + β * q m) (r m + β)) :=
      continuousOn_finsetSum _ fun y _ => continuousOn_const.mul (continuousOn_const.div
        (continuousOn_id.sub continuousOn_const) fun c hc => (hpos c hc y).ne')
    have h0 : 1 ≤ ∑ y, q y * (β / (r m + β * q m - r y)) := by
      have e : q m * (β / (r m + β * q m - r m)) = 1 := by
        have := (hq m).ne'
        rw [add_sub_cancel_left]
        field_simp
      refine e.symm.le.trans (single_le_sum (f := fun y => q y * (β / (r m + β * q m - r y)))
        (fun y _ => mul_nonneg (hq y).le (div_pos hβ (hpos _ ⟨le_rfl, hle⟩ y)).le) (mem_univ m))
    have h2 : ∑ y, q y * (β / (r m + β - r y)) ≤ 1 := by
      calc ∑ y, q y * (β / (r m + β - r y)) ≤ ∑ y, q y * 1 :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((div_le_one
              (hpos _ ⟨hle, le_rfl⟩ y)).2 (by linarith [hm y (mem_univ y)])) (hq y).le
        _ = 1 := by simp [hq1]
    obtain ⟨c, hc, hΦ⟩ := intermediate_value_Icc' hle hcont ⟨h2, h0⟩
    exact ⟨c, fun y => sub_pos.1 (hpos c hc y), hΦ⟩
  · have H := sum_mul_sub_fDiv_le (f := fun t => -Real.log t) (D := Set.Ioi 0) (c := c) hβ hq
      (fun y => div_pos hβ (sub_pos.2 (hc y))) h1 (htan c hc)
      (fun y => div_pos (hπ y) (hq y)) hπ1
    exact ⟨H.1, H.2 (neg_strictConvexOn_iff.2 strictConcaveOn_log_Ioi)⟩

/-- **The $\chi^2$ case.** Let $Y$ be a nonempty finite set, $q$ a distribution on $Y$ with
$q(y) > 0$ for every $y$, $r$ a reward and $\beta > 0$, and let $f(t) = (t - 1)^2$. Let
$\pi^*_\lambda(y) = q(y) \max(0, 1 + (r(y) - \lambda) / (2 \beta))$. There is a real number
$\lambda$ with $\sum_y \pi^*_\lambda(y) = 1$. For every such $\lambda$, $\pi^*_\lambda(y) = 0$
exactly when $r(y) \le \lambda - 2 \beta$, and for every vector $\pi \ge 0$ summing to $1$,

$$\sum_{y \in Y} \pi(y) r(y) - \beta D_f(\pi \,\|\, q) \le
  \sum_{y \in Y} \pi^*_\lambda(y) r(y) - \beta D_f(\pi^*_\lambda \,\|\, q),$$

with equality only for $\pi = \pi^*_\lambda$.

Source: derived here. Background: C. Wang, Y. Jiang, C. Yang, H. Liu and Y. Chen, *Beyond Reverse
KL: Generalizing Direct Preference Optimization with Diverse Divergence Constraints*, International
Conference on Learning Representations, 2024 (not read; unverified). -/
theorem sum_mul_sub_fDiv_sq_sub_one_le [Nonempty Y] {q r : Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    (∃ c, ∑ y, q y * max 0 (1 + (r y - c) / (2 * β)) = 1) ∧
      ∀ c, ∑ y, q y * max 0 (1 + (r y - c) / (2 * β)) = 1 →
        (∀ y, q y * max 0 (1 + (r y - c) / (2 * β)) = 0 ↔ r y ≤ c - 2 * β) ∧
        ∀ π : Y → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 →
          (∑ y, π y * r y - β * fDiv (fun t => (t - 1) ^ 2) π q ≤
            ∑ y, q y * max 0 (1 + (r y - c) / (2 * β)) * r y -
              β * fDiv (fun t => (t - 1) ^ 2)
                (fun y => q y * max 0 (1 + (r y - c) / (2 * β))) q) ∧
          (∑ y, π y * r y - β * fDiv (fun t => (t - 1) ^ 2) π q =
            ∑ y, q y * max 0 (1 + (r y - c) / (2 * β)) * r y -
              β * fDiv (fun t => (t - 1) ^ 2)
                (fun y => q y * max 0 (1 + (r y - c) / (2 * β))) q →
            π = fun y => q y * max 0 (1 + (r y - c) / (2 * β))) := by
  have h2β : 0 < 2 * β := by linarith
  have htan : ∀ c y, ∀ s ∈ Set.Ici (0 : ℝ), (max 0 (1 + (r y - c) / (2 * β)) - 1) ^ 2 +
      (r y - c) / β * (s - max 0 (1 + (r y - c) / (2 * β))) ≤ (s - 1) ^ 2 := by
    intro c y s hs
    have h := sq_sub_one_add_le ((r y - c) / β) (Set.mem_Ici.1 hs)
    rwa [show (r y - c) / β / 2 = (r y - c) / (2 * β) by rw [div_div, mul_comm]] at h
  refine ⟨?_, fun c h1 => ⟨fun y => ?_, fun π hπ hπ1 => ?_⟩⟩
  · obtain ⟨m, -, hm⟩ := exists_max_image univ r univ_nonempty
    obtain ⟨m₀, -, hm₀⟩ := exists_min_image univ r univ_nonempty
    have hle : r m₀ ≤ r m + 2 * β := by linarith [hm₀ m (mem_univ m)]
    have hcont : ContinuousOn (fun c => ∑ y, q y * max 0 (1 + (r y - c) / (2 * β)))
        (Set.Icc (r m₀) (r m + 2 * β)) := by
      fun_prop
    have h0 : 1 ≤ ∑ y, q y * max 0 (1 + (r y - r m₀) / (2 * β)) := by
      calc (1 : ℝ) = ∑ y, q y * 1 := by simp [hq1]
        _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_max_of_le_right
            (le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (hm₀ y (mem_univ y))) h2β.le)))
            (hq y).le
    have h2 : ∑ y, q y * max 0 (1 + (r y - (r m + 2 * β)) / (2 * β)) ≤ 1 := by
      have : ∀ y, max 0 (1 + (r y - (r m + 2 * β)) / (2 * β)) = 0 := fun y => by
        refine max_eq_left ?_
        have : (r y - (r m + 2 * β)) / (2 * β) ≤ -1 :=
          (div_le_iff₀ h2β).2 (by linarith [hm y (mem_univ y)])
        linarith
      simp [this]
    obtain ⟨c, -, hΦ⟩ := intermediate_value_Icc' hle hcont ⟨h2, h0⟩
    exact ⟨c, hΦ⟩
  · rw [mul_eq_zero, or_iff_right (hq y).ne', max_eq_left_iff]
    constructor
    · intro h
      have := (div_le_iff₀ h2β).1 (show (r y - c) / (2 * β) ≤ -1 by linarith)
      linarith
    · intro h
      have : (r y - c) / (2 * β) ≤ -1 := (div_le_iff₀ h2β).2 (by linarith)
      linarith
  · have H := sum_mul_sub_fDiv_le (f := fun t => (t - 1) ^ 2) (D := Set.Ici 0) (c := c) hβ hq
      (fun y => le_max_left _ _) h1 (htan c) (fun y => div_nonneg (hπ y) (hq y).le) hπ1
    exact ⟨H.1, H.2 strictConvexOn_sq_sub_one⟩

end Cslib.MachineLearning.FDivergenceRegularized
