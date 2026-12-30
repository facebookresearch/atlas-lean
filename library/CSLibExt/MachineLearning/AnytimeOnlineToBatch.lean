/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Anytime online-to-batch conversion

Let $K$ be a convex subset of a real inner product space, $w_1, w_2, \ldots$ points of $K$ (for
example the iterates of an online learner), $\alpha_t > 0$ weights with partial sums
$A_t = \sum_{s \le t} \alpha_s$, and $x_t = A_t^{-1} \sum_{s \le t} \alpha_s w_s$ the weighted
averages. If $g_t$ is a subgradient at $x_t$, relative to $K$, of a function $F$, then for every
comparator $u \in K$ and every $T \ge 1$,

$$A_T \bigl(F(x_T) - F(u)\bigr) \le \sum_{t \le T} \alpha_t \langle g_t, w_t - u \rangle.$$

The right side is the regret of the points $w_t$ against $u$ on the linear losses
$w \mapsto \alpha_t \langle g_t, w \rangle$, whose gradients are taken at the averages, so any
regret bound $R_T$ for a learner on these losses gives $F(x_T) - F(u) \le R_T / A_T$ at every $T$.

## Implementation notes

Rounds are indexed from $0$, and the average after round $t$ is Mathlib's center of mass of the
first $t + 1$ points with the first $t + 1$ weights. The proof uses only the subgradient
inequalities at $x_t$, towards $x_{t-1}$ and towards $u$: with
$A_{t-1}(x_{t-1} - x_t) = \alpha_t (x_t - w_t)$ they give
$A_t F(x_t) - A_{t-1} F(x_{t-1}) \le \alpha_t F(u) + \alpha_t \langle g_t, w_t - u \rangle$, which
telescopes. No convexity of $F$ is assumed beyond these inequalities.

## References

* A. Cutkosky, *Anytime Online-to-Batch, Optimism and Acceleration*, ICML 2019
  (not read; unverified), as background on the anytime conversion.
-/

@[expose] public section

namespace Cslib.MachineLearning.AnytimeOnlineToBatch

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The weighted average `x_t = A_t⁻¹ ∑_{s ≤ t} α_s w_s` of the first `t + 1` points.
@[nolint docBlame]
noncomputable def anytimeAverage (α : ℕ → ℝ) (w : ℕ → E) (t : ℕ) : E :=
  (range (t + 1)).centerMass α w

private theorem sum_pos_of_le {α : ℕ → ℝ} {T : ℕ} (hα : ∀ t ≤ T, 0 < α t) {t : ℕ} (ht : t ≤ T) :
    0 < ∑ s ∈ range (t + 1), α s :=
  sum_pos (fun s hs => hα s (by simp at hs; omega)) nonempty_range_add_one

-- `A_t x_t = ∑_{s ≤ t} α_s w_s`.
private theorem sum_smul_anytimeAverage {α : ℕ → ℝ} {w : ℕ → E} {t : ℕ}
    (hpos : 0 < ∑ s ∈ range (t + 1), α s) :
    (∑ s ∈ range (t + 1), α s) • anytimeAverage α w t = ∑ s ∈ range (t + 1), α s • w s := by
  rw [anytimeAverage, centerMass, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem anytimeAverage_mem {K : Set E} (hK : Convex ℝ K) {α : ℕ → ℝ} {w : ℕ → E}
    {T : ℕ} (hα : ∀ t ≤ T, 0 < α t) (hw : ∀ t ≤ T, w t ∈ K) {t : ℕ} (ht : t ≤ T) :
    anytimeAverage α w t ∈ K :=
  hK.centerMass_mem (fun s hs => (hα s (by simp at hs; omega)).le) (sum_pos_of_le hα ht)
    (fun s hs => hw s (by simp at hs; omega))

-- The telescoped inequality `A_T F(x_T) ≤ A_T F(u) + ∑_{t ≤ T} α_t ⟪g_t, w_t - u⟫`.
private theorem sum_mul_le {K : Set E} (hK : Convex ℝ K) {F : E → ℝ} {α : ℕ → ℝ} {w g : ℕ → E}
    {u : E} (hu : u ∈ K) :
    ∀ T : ℕ, (∀ t ≤ T, 0 < α t) → (∀ t ≤ T, w t ∈ K) →
      (∀ t ≤ T, ∀ y ∈ K, F (anytimeAverage α w t) + ⟪g t, y - anytimeAverage α w t⟫ ≤ F y) →
      (∑ t ∈ range (T + 1), α t) * F (anytimeAverage α w T) ≤
        (∑ t ∈ range (T + 1), α t) * F u + ∑ t ∈ range (T + 1), α t * ⟪g t, w t - u⟫
  | 0, hα, hw, hg => by
    have hx : anytimeAverage α w 0 = w 0 := by
      have h := sum_smul_anytimeAverage (w := w) (sum_pos_of_le hα le_rfl)
      simp only [zero_add, range_one, sum_singleton] at h
      exact smul_right_injective E (hα 0 le_rfl).ne' h
    have h := hg 0 le_rfl u hu
    rw [hx] at h
    simp only [zero_add, range_one, sum_singleton]
    have hin : ⟪g 0, u - w 0⟫ = -⟪g 0, w 0 - u⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hin] at h
    rw [hx]
    nlinarith [hα 0 le_rfl]
  | T + 1, hα, hw, hg => by
    have ih := sum_mul_le hK hu T (fun t ht => hα t (by omega)) (fun t ht => hw t (by omega))
      (fun t ht => hg t (by omega))
    set S := ∑ t ∈ range (T + 1), α t
    set a := α (T + 1)
    set x := anytimeAverage α w T
    set x' := anytimeAverage α w (T + 1)
    set G := g (T + 1)
    have hS : 0 < S := sum_pos_of_le hα (Nat.le_succ T)
    have ha : 0 < a := hα (T + 1) le_rfl
    have hS' : ∑ t ∈ range (T + 1 + 1), α t = S + a := sum_range_succ α (T + 1)
    -- `S (x - x') = a (x' - w)`
    have hvec : S • (x - x') = a • (x' - w (T + 1)) := by
      have h1 := sum_smul_anytimeAverage (w := w) hS
      have h2 := sum_smul_anytimeAverage (w := w) (t := T + 1) (by rw [hS']; positivity)
      rw [hS', sum_range_succ] at h2
      change S • x = _ at h1
      change (S + a) • x' = _ + a • w (T + 1) at h2
      rw [← h1, add_smul] at h2
      rw [smul_sub, smul_sub]
      linear_combination (norm := module) -h2
    have hx_mem : x ∈ K := anytimeAverage_mem hK hα hw (Nat.le_succ T)
    have h1 := hg (T + 1) le_rfl x hx_mem
    have h2 := hg (T + 1) le_rfl u hu
    change F x' + ⟪G, x - x'⟫ ≤ F x at h1
    change F x' + ⟪G, u - x'⟫ ≤ F u at h2
    have e1 : S * ⟪G, x - x'⟫ = a * ⟪G, x' - w (T + 1)⟫ := by
      rw [← real_inner_smul_right, hvec, real_inner_smul_right]
    have e2 : ⟪G, x' - w (T + 1)⟫ + ⟪G, u - x'⟫ = -⟪G, w (T + 1) - u⟫ := by
      rw [← inner_add_right, ← inner_neg_right]
      congr 1
      abel
    rw [hS', sum_range_succ]
    change (S + a) * F x' ≤ (S + a) * F u + (∑ t ∈ range (T + 1), α t * ⟪g t, w t - u⟫ +
      a * ⟪G, w (T + 1) - u⟫)
    have h1' := mul_le_mul_of_nonneg_left h1 hS.le
    have h2' := mul_le_mul_of_nonneg_left h2 ha.le
    nlinarith [ih, h1', h2', e1, e2]

/-- **Anytime online-to-batch conversion.** Let $E$ be a real inner product space, $K \subseteq E$
a convex set and $F : E \to \mathbb{R}$ a function. Let $T \ge 1$, let $w_1, \ldots, w_T$ be points
of $K$ and $\alpha_1, \ldots, \alpha_T > 0$ weights, and for $t \le T$ let
$A_t = \sum_{s \le t} \alpha_s$ and $x_t = A_t^{-1} \sum_{s \le t} \alpha_s w_s$. Let
$g_1, \ldots, g_T \in E$ be subgradients of $F$ at the averages relative to $K$:
$F(y) \ge F(x_t) + \langle g_t, y - x_t \rangle$ for every $t \le T$ and every $y \in K$. Then
each average $x_t$, for $t \le T$, lies in $K$, and for every $u \in K$,

$$A_T \bigl(F(x_T) - F(u)\bigr) \le \sum_{t=1}^{T} \alpha_t \langle g_t, w_t - u \rangle.$$

So if $\sum_{t=1}^{T} \alpha_t \langle g_t, w_t - u \rangle \le R$ for a real number $R$, that is,
if the points $w_t$ have regret at most $R$ against $u$ on the linear losses
$w \mapsto \alpha_t \langle g_t, w \rangle$, then the last average satisfies
$F(x_T) - F(u) \le R / A_T$.

Source: derived here. Background: A. Cutkosky, *Anytime Online-to-Batch, Optimism and
Acceleration*, ICML 2019 (not read; unverified). -/
theorem anytime_online_to_batch {K : Set E} (hK : Convex ℝ K) (F : E → ℝ) (α : ℕ → ℝ)
    (w g : ℕ → E) (T : ℕ) (hα : ∀ t ≤ T, 0 < α t) (hw : ∀ t ≤ T, w t ∈ K)
    (hg : ∀ t ≤ T, ∀ y ∈ K, F (anytimeAverage α w t) + ⟪g t, y - anytimeAverage α w t⟫ ≤ F y) :
    (∀ t ≤ T, anytimeAverage α w t ∈ K) ∧
    (∀ u ∈ K, (∑ t ∈ range (T + 1), α t) * (F (anytimeAverage α w T) - F u) ≤
      ∑ t ∈ range (T + 1), α t * ⟪g t, w t - u⟫) ∧
    ∀ u ∈ K, ∀ R : ℝ, ∑ t ∈ range (T + 1), α t * ⟪g t, w t - u⟫ ≤ R →
      F (anytimeAverage α w T) - F u ≤ R / ∑ t ∈ range (T + 1), α t := by
  have hmain : ∀ u ∈ K, (∑ t ∈ range (T + 1), α t) * (F (anytimeAverage α w T) - F u) ≤
      ∑ t ∈ range (T + 1), α t * ⟪g t, w t - u⟫ := fun u hu => by
    have := sum_mul_le hK hu T hα hw hg
    rw [mul_sub]
    linarith
  refine ⟨fun t ht => anytimeAverage_mem hK hα hw ht, hmain, fun u hu R hR => ?_⟩
  have hS := sum_pos_of_le hα le_rfl
  rw [le_div_iff₀ hS, mul_comm]
  exact (hmain u hu).trans hR

end Cslib.MachineLearning.AnytimeOnlineToBatch
