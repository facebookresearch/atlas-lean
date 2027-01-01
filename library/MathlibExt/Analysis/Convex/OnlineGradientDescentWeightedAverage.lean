/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex
public import Mathlib.Analysis.Convex.Jensen

/-!
# Weighted averaging for strongly convex online gradient descent

For `α`-strongly convex losses, online gradient descent with the step sizes
`η t = 2 / (α * (t + 2))` (rounds counted from `t = 0`) has weighted regret
`∑_{t < T} (t + 1) * (f t (x t) - f t u) ≤ T * G ^ 2 / α`
(`ogd_weighted_regret_strongly_convex`). For a single convex loss `f`, the iterates averaged with
the weights `t + 1` therefore satisfy `f x̄ - f u ≤ 2 * G ^ 2 / (α * (T + 1))`
(`ogd_weighted_average_strongly_convex`): the `log T` of the uniform average in
`OnlineGradientDescentStronglyConvex.ogd_regret_strongly_convex` disappears.

## Implementation notes

The setting is that of `OnlineGradientDescentStronglyConvex`: an abstract iterate sequence
satisfying the projected update, a `1`-Lipschitz projection fixing the comparator `u`, and only
the comparator instance of strong convexity. Each round is bounded by main's one-step inequality
`ogd_strongly_convex_step`; multiplied by `t + 1`, its distance terms become
`(α / 4) * (t * (t + 1) * ‖x t - u‖ ^ 2 - (t + 1) * (t + 2) * ‖x (t + 1) - u‖ ^ 2)`, which
telescope to a nonpositive quantity, and its gradient term is at most `G ^ 2 / α`. The average
bound is Jensen's inequality (`ConvexOn.map_sum_le`) with the weights `2 * (t + 1) / (T * (T + 1))`.
The hypotheses are required only on the rounds `t < T`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.OnlineGradientDescentWeightedAverage

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex

-- The weights `t + 1` over the rounds `t < T` sum to `T * (T + 1) / 2`.
private theorem sum_range_add_one (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- **Weighted regret of strongly convex online gradient descent.** Let $E$ be a real inner
product space, $\alpha > 0$, $G \in \mathbb{R}$ and $T \in \mathbb{N}$, and let $\Pi : E \to E$ be
1-Lipschitz with $\Pi(u) = u$ for a comparator $u \in E$. Let $f_t : E \to \mathbb{R}$ be losses,
$g_t : E \to E$ maps and $x_0, x_1, \dots \in E$ points such that, for every round $t < T$,
$$x_{t+1} = \Pi\Bigl(x_t - \frac{2}{\alpha (t + 2)}\, g_t(x_t)\Bigr),$$
$\lVert g_t(x_t) \rVert \le G$, and the strong-convexity inequality at the comparator
$f_t(x_t) + \langle g_t(x_t), u - x_t \rangle + \frac{\alpha}{2} \lVert u - x_t \rVert^2 \le f_t(u)$
holds. Then the regret weighted by $t + 1$ satisfies
$$\sum_{t=0}^{T-1} (t + 1) \bigl(f_t(x_t) - f_t(u)\bigr) \le \frac{T\, G^2}{\alpha}.$$

Source: derived here. -/
theorem ogd_weighted_regret_strongly_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (proj : E → E) (f : ℕ → E → ℝ) (g : ℕ → E → E) (α G : ℝ)
    (x : ℕ → E) (u : E) (T : ℕ) (hα : 0 < α) (hproj : LipschitzWith 1 proj)
    (hproju : proj u = u)
    (hupd : ∀ t < T, x (t + 1) = proj (x t - (2 / (α * ((t : ℝ) + 2))) • g t (x t)))
    (hsc : ∀ t < T, f t (x t) + ⟪g t (x t), u - x t⟫_ℝ + (α / 2) * ‖u - x t‖ ^ 2 ≤ f t u)
    (hG : ∀ t < T, ‖g t (x t)‖ ≤ G) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (f t (x t) - f t u) ≤ T * G ^ 2 / α := by
  set A : ℕ → ℝ := fun t => (t : ℝ) * ((t : ℝ) + 1) * ‖x t - u‖ ^ 2 with hA
  -- one round, multiplied by `t + 1`
  have hround : ∀ t ∈ Finset.range T,
      ((t : ℝ) + 1) * (f t (x t) - f t u) ≤ (α / 4) * (A t - A (t + 1)) + G ^ 2 / α := by
    intro t ht
    have htT := Finset.mem_range.1 ht
    have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
    set c : ℝ := 1 / (α * ((t : ℝ) + 2)) with hc
    have hc0 : 0 < c := by positivity
    have hη : 0 < 2 / (α * ((t : ℝ) + 2)) := by positivity
    have h1 := ogd_strongly_convex_step proj f g α _ x u t hη hproj hproju (hupd t htT)
      (hsc t htT)
    rw [norm_sub_rev u (x t)] at h1
    have hdiv : (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * (2 / (α * ((t : ℝ) + 2)))) =
        α * ((t : ℝ) + 2) / 4 * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) := by
      field_simp
      ring
    have hhalf : 2 / (α * ((t : ℝ) + 2)) / 2 = c := by
      rw [hc]; field_simp
    rw [hdiv, hhalf] at h1
    have hcα : ((t : ℝ) + 2) * c = 1 / α := by
      rw [hc]; field_simp
    have hg : ‖g t (x t)‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG t htT) 2
    have hcg : c * ‖g t (x t)‖ ^ 2 ≤ c * G ^ 2 := mul_le_mul_of_nonneg_left hg hc0.le
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    have hAt : A t - A (t + 1) = (t : ℝ) * ((t : ℝ) + 1) * ‖x t - u‖ ^ 2 -
        ((t : ℝ) + 1) * ((t : ℝ) + 2) * ‖x (t + 1) - u‖ ^ 2 := by
      simp only [hA]; push_cast; ring
    have hGα : G ^ 2 / α = ((t : ℝ) + 2) * c * G ^ 2 := by rw [hcα]; ring
    rw [hAt, hGα]
    have hcG : 0 ≤ c * G ^ 2 := mul_nonneg hc0.le (sq_nonneg G)
    nlinarith [hmul, hcg, hcG]
  have hsum := Finset.sum_le_sum hround
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' A T] at hsum
  have hA0 : A 0 = 0 := by simp [hA]
  have hAT : 0 ≤ A T := by simp only [hA]; positivity
  have hconst : ∑ _t ∈ Finset.range T, G ^ 2 / α = T * G ^ 2 / α := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hconst, hA0] at hsum
  have hα4 : 0 < α / 4 := by positivity
  nlinarith [hsum, hAT, hα4]

/-- **Weighted averaging for strongly convex online gradient descent.** Let $E$ be a real inner
product space, $\alpha > 0$, $G \in \mathbb{R}$ and $T \ge 1$, let $K \subseteq E$ be convex and
$f : E \to \mathbb{R}$ convex on $K$, and let $\Pi : E \to E$ be 1-Lipschitz with $\Pi(u) = u$ for
a comparator $u \in E$. Let $g_t : E \to E$ be maps and $x_0, x_1, \dots \in E$ points such that,
for every round $t < T$, $x_t \in K$,
$$x_{t+1} = \Pi\Bigl(x_t - \frac{2}{\alpha (t + 2)}\, g_t(x_t)\Bigr),$$
$\lVert g_t(x_t) \rVert \le G$, and the strong-convexity inequality at the comparator
$f(x_t) + \langle g_t(x_t), u - x_t \rangle + \frac{\alpha}{2} \lVert u - x_t \rVert^2 \le f(u)$
holds. Then the average of $x_0, \dots, x_{T-1}$ with weights proportional to $t + 1$,
$$\bar x_T = \sum_{t=0}^{T-1} \frac{2(t + 1)}{T(T + 1)}\, x_t,$$
satisfies
$$f(\bar x_T) - f(u) \le \frac{2 G^2}{\alpha (T + 1)}.$$

Source: derived here. -/
theorem ogd_weighted_average_strongly_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (proj : E → E) {K : Set E} (f : E → ℝ) (g : ℕ → E → E) (α G : ℝ)
    (x : ℕ → E) (u : E) {T : ℕ} (hα : 0 < α) (hT : 1 ≤ T) (hf : ConvexOn ℝ K f)
    (hproj : LipschitzWith 1 proj) (hproju : proj u = u) (hxK : ∀ t < T, x t ∈ K)
    (hupd : ∀ t < T, x (t + 1) = proj (x t - (2 / (α * ((t : ℝ) + 2))) • g t (x t)))
    (hsc : ∀ t < T, f (x t) + ⟪g t (x t), u - x t⟫_ℝ + (α / 2) * ‖u - x t‖ ^ 2 ≤ f u)
    (hG : ∀ t < T, ‖g t (x t)‖ ≤ G) :
    f (∑ t ∈ Finset.range T, (2 * ((t : ℝ) + 1) / ((T : ℝ) * ((T : ℝ) + 1))) • x t) - f u ≤
      2 * G ^ 2 / (α * ((T : ℝ) + 1)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set W : ℝ := (T : ℝ) * ((T : ℝ) + 1) with hW
  have hW0 : 0 < W := by positivity
  set w : ℕ → ℝ := fun t => 2 * ((t : ℝ) + 1) / W with hw
  have hw0 : ∀ t ∈ Finset.range T, 0 ≤ w t := fun t _ => by simp only [hw]; positivity
  have hw1 : ∑ t ∈ Finset.range T, w t = 1 := by
    simp only [hw, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, sum_range_add_one, hW]
    field_simp
  have hJ := hf.map_sum_le hw0 hw1 fun t ht => hxK t (Finset.mem_range.1 ht)
  have hreg := ogd_weighted_regret_strongly_convex proj (fun _ => f) g α G x u T hα hproj hproju
    hupd hsc hG
  -- the Jensen bound, centred at `f u`
  have hcentre : ∑ t ∈ Finset.range T, w t • f (x t) - f u =
      (2 / W) * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (f (x t) - f u) := by
    have hfu : ∑ t ∈ Finset.range T, w t * f u = f u := by rw [← Finset.sum_mul, hw1, one_mul]
    conv_lhs => rw [← hfu, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hw, smul_eq_mul]
    ring
  calc f (∑ t ∈ Finset.range T, w t • x t) - f u
      ≤ ∑ t ∈ Finset.range T, w t • f (x t) - f u := by linarith
    _ = (2 / W) * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (f (x t) - f u) := hcentre
    _ ≤ (2 / W) * (T * G ^ 2 / α) := by gcongr
    _ = 2 * G ^ 2 / (α * ((T : ℝ) + 1)) := by
        rw [hW]; field_simp

end MathlibExt.Analysis.Convex.OnlineGradientDescentWeightedAverage
