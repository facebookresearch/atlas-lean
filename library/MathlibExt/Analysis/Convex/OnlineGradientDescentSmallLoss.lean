/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.OnlineGradientDescent
public import MathlibExt.Analysis.Convex.GradientDescent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.Convex.FirstOrderCondition

/-!
# Small-loss regret of online gradient descent

Projected online gradient descent on convex, differentiable, nonnegative losses whose gradients
are $H$-Lipschitz has regret at most $\|x_0 - u\|^2/\eta + 2\eta H L$ against a comparator $u$ of
cumulative loss $L$, for steps $0 < \eta \le 1/(2H)$. With the step tuned to bounds $D$ on
$\|x_0 - u\|$ and $L$ on that loss, the regret is at most $2D\sqrt{2HL} + 2HD^2$: bounded when the
comparator's total loss is bounded.

## Main results

* The regret bound for a fixed step.
* The regret bound for the tuned step.

The proof combines Zinkevich's regret bound for online gradient descent with the bound
$\|\nabla f\|^2 \le 2Hf$ for nonnegative $H$-smooth functions, both already in the library.

## References

* N. Srebro, K. Sridharan and A. Tewari, *Smoothness, Low Noise and Fast Rates*, NeurIPS 2010 (not
  read; unverified), as background.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss

open Finset MetaMathlibExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Small-loss regret of online gradient descent.** Let $E$ be a real Hilbert space, $H \ge 0$,
and for each round $t = 0, 1, 2, \dots$ let $f_t : E \to \mathbb{R}$ be convex, differentiable and
nonnegative, with $\nabla f_t$ being $H$-Lipschitz. Let $\Pi : E \to E$ be $1$-Lipschitz with
$\Pi(u) = u$ for a comparator $u \in E$, let $\eta > 0$ with $\eta H \le 1/2$, and run projected
online gradient descent $x_{t+1} = \Pi(x_t - \eta \nabla f_t(x_t))$ from $x_0 \in E$. Then for every
$T$,

$$\sum_{t < T} \bigl(f_t(x_t) - f_t(u)\bigr)
  \le \frac{\|x_0 - u\|^2}{\eta} + 2\eta H \sum_{t < T} f_t(u).$$

Source: derived here. Background: N. Srebro, K. Sridharan and A. Tewari, *Smoothness, Low Noise
and Fast Rates*, NeurIPS 2010 (not read; unverified). -/
theorem regret_le_of_smooth_nonneg {proj : E → E} {f : ℕ → E → ℝ} {H η : ℝ} (hH : 0 ≤ H)
    (hconvex : ∀ t, ConvexOn ℝ Set.univ (f t)) (hdiff : ∀ t, Differentiable ℝ (f t))
    (hsmooth : ∀ t, LipschitzWith ⟨H, hH⟩ (gradient (f t))) (hnonneg : ∀ t x, 0 ≤ f t x)
    (hη : 0 < η) (hηH : 2 * η * H ≤ 1) (hproj : LipschitzWith 1 proj) (u : E)
    (hprojU : proj u = u) (x0 : E) (T : ℕ) :
    ∑ t ∈ range T, (f t (ogdIter proj (fun t => gradient (f t)) η x0 t) - f t u) ≤
      ‖x0 - u‖ ^ 2 / η + 2 * η * H * ∑ t ∈ range T, f t u := by
  set x := ogdIter proj (fun t => gradient (f t)) η x0 with hx
  -- Zinkevich's bound, through the gradient inequality of convex functions
  have hsub : ∀ (t : ℕ) (y : E), f t y + inner ℝ (gradient (f t) y) (u - y) ≤ f t u := by
    intro t y
    simpa using MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn
      (hconvex t) (Set.mem_univ y) (Set.mem_univ u) (hdiff t y).hasGradientAt.hasFDerivAt
  have hz := ogd_regret (g := fun t => gradient (f t)) hη hproj u hprojU hsub x0 T
  -- the gradients are bounded by the losses
  have hgrad : ∀ t, ‖gradient (f t) (x t)‖ ^ 2 ≤ 2 * H * f t (x t) := fun t => by
    have := gradientDescent_norm_gradient_sq_le hH (hdiff t) (hsmooth t) (hnonneg t) (x t)
    simpa using this
  have hsumg : ∑ t ∈ range T, ‖gradient (f t) (x t)‖ ^ 2 ≤
      2 * H * ∑ t ∈ range T, f t (x t) := by
    rw [mul_sum]
    exact sum_le_sum fun t _ => hgrad t
  set R := ∑ t ∈ range T, (f t (x t) - f t u) with hR
  set Lu := ∑ t ∈ range T, f t u with hLu
  have hsplit : ∑ t ∈ range T, f t (x t) = R + Lu := by
    rw [hR, hLu, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hLu0 : 0 ≤ Lu := sum_nonneg fun t _ => hnonneg t u
  have hD0 : 0 ≤ ‖x0 - u‖ ^ 2 := sq_nonneg _
  -- `(1 - ηH) R ≤ ‖x₀ - u‖² / (2η) + ηH Lu`, and `1 - ηH ≥ 1/2`
  have hkey : R ≤ ‖x0 - u‖ ^ 2 / (2 * η) + η * H * (R + Lu) := by
    have h1 : (η / 2) * ∑ t ∈ range T, ‖gradient (f t) (x t)‖ ^ 2 ≤ (η / 2) * (2 * H * (R + Lu)) :=
      by rw [← hsplit]; exact mul_le_mul_of_nonneg_left hsumg (by positivity)
    have h2 : (η / 2) * (2 * H * (R + Lu)) = η * H * (R + Lu) := by ring
    linarith
  have hdiv : ‖x0 - u‖ ^ 2 / η = 2 * (‖x0 - u‖ ^ 2 / (2 * η)) := by
    field_simp
  have hc : 0 ≤ ‖x0 - u‖ ^ 2 / (2 * η) := by positivity
  have hηH0 : 0 ≤ η * H := mul_nonneg hη.le hH
  rw [hdiv]
  rcases le_or_gt R 0 with hR0 | hR0
  · nlinarith
  · nlinarith

-- The tuned step `min (1/(2H)) (D/√(2HL))`, or `1/(2H)` when `L = 0`.
@[nolint docBlame]
noncomputable def tunedStep (H D L : ℝ) : ℝ :=
  if L = 0 then 1 / (2 * H) else min (1 / (2 * H)) (D / √(2 * H * L))

/-- **Small-loss regret of online gradient descent with a tuned step.** Let $E$ be a real Hilbert
space, $H > 0$, and for each round $t = 0, 1, 2, \dots$ let $f_t : E \to \mathbb{R}$ be convex,
differentiable and nonnegative, with $\nabla f_t$ being $H$-Lipschitz. Let $\Pi : E \to E$ be
$1$-Lipschitz with $\Pi(u) = u$ for a comparator $u \in E$, let $x_0 \in E$, $D > 0$ and $L$ be such
that $\|x_0 - u\| \le D$ and $\sum_{t < T} f_t(u) \le L$, and run projected online gradient descent
$x_{t+1} = \Pi(x_t - \eta \nabla f_t(x_t))$ from $x_0$ with the step $\eta = 1/(2H)$ if $L = 0$ and
$\eta = \min\bigl(1/(2H),\, D/\sqrt{2HL}\bigr)$ otherwise. Then

$$\sum_{t < T} \bigl(f_t(x_t) - f_t(u)\bigr) \le 2D\sqrt{2HL} + 2HD^2.$$

Source: derived here. Background: N. Srebro, K. Sridharan and A. Tewari, *Smoothness, Low Noise
and Fast Rates*, NeurIPS 2010 (not read; unverified). -/
theorem regret_le_tunedStep {proj : E → E} {f : ℕ → E → ℝ} {H D L : ℝ} (hH : 0 < H)
    (hconvex : ∀ t, ConvexOn ℝ Set.univ (f t)) (hdiff : ∀ t, Differentiable ℝ (f t))
    (hsmooth : ∀ t, LipschitzWith ⟨H, hH.le⟩ (gradient (f t))) (hnonneg : ∀ t x, 0 ≤ f t x)
    (hproj : LipschitzWith 1 proj) (u : E) (hprojU : proj u = u) (x0 : E) (hD : 0 < D)
    (hx0 : ‖x0 - u‖ ≤ D) (T : ℕ) (hL : ∑ t ∈ range T, f t u ≤ L) :
    ∑ t ∈ range T, (f t (ogdIter proj (fun t => gradient (f t)) (tunedStep H D L) x0 t) - f t u)
      ≤ 2 * D * √(2 * H * L) + 2 * H * D ^ 2 := by
  have hL0 : 0 ≤ L := (sum_nonneg fun t _ => hnonneg t u).trans hL
  set η := tunedStep H D L with hηdef
  have hHinv : 0 < 1 / (2 * H) := by positivity
  have hsqrt0 : 0 ≤ √(2 * H * L) := Real.sqrt_nonneg _
  -- the step is positive and at most `1/(2H)`
  have hη : 0 < η ∧ η ≤ 1 / (2 * H) := by
    rw [hηdef, tunedStep]
    split_ifs with hL0'
    · exact ⟨hHinv, le_rfl⟩
    · have hs : 0 < √(2 * H * L) :=
        Real.sqrt_pos.2 (by positivity [lt_of_le_of_ne hL0 (Ne.symm hL0')])
      exact ⟨lt_min hHinv (div_pos hD hs), min_le_left _ _⟩
  have hηH : 2 * η * H ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hη.2 (by positivity : (0 : ℝ) ≤ 2 * H)
    rw [mul_one_div_cancel (by positivity : (2 * H) ≠ 0)] at this
    linarith
  have h1 := regret_le_of_smooth_nonneg hH.le hconvex hdiff hsmooth hnonneg hη.1 hηH hproj u
    hprojU x0 T
  -- replace `‖x₀ - u‖` by `D` and the comparator's loss by `L`
  have hD2 : ‖x0 - u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx0 2
  have h2 : ‖x0 - u‖ ^ 2 / η + 2 * η * H * ∑ t ∈ range T, f t u ≤ D ^ 2 / η + 2 * η * H * L :=
    add_le_add (div_le_div_of_nonneg_right hD2 hη.1.le)
      (mul_le_mul_of_nonneg_left hL (by positivity [hη.1]))
  refine h1.trans (h2.trans ?_)
  -- the two choices of the step
  rcases eq_or_lt_of_le hL0 with hLz | hLpos
  · have hηv : η = 1 / (2 * H) := by rw [hηdef, tunedStep, ite_eq_left hLz.symm]
    rw [hηv, ← hLz, mul_zero, mul_zero, Real.sqrt_zero, mul_zero, zero_add, add_zero]
    field_simp
    rfl
  · set s := √(2 * H * L) with hs
    have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = 2 * H * L := Real.sq_sqrt (by positivity)
    have hηmin : η = min (1 / (2 * H)) (D / s) := by
      rw [hηdef, tunedStep, ite_eq_right hLpos.ne']
    rcases le_total (D / s) (1 / (2 * H)) with hle | hle
    · -- `η = D / s`: both terms equal `D s`
      have hηv : η = D / s := by rw [hηmin, min_eq_right hle]
      rw [hηv]
      have e1 : D ^ 2 / (D / s) = D * s := by field_simp
      have e2 : 2 * (D / s) * H * L = D * s := by
        field_simp
        nlinarith [hs2]
      rw [e1, e2]
      nlinarith [sq_nonneg D, hH]
    · -- `η = 1/(2H)` and `s ≤ 2HD`, so `L ≤ D s`
      have hηv : η = 1 / (2 * H) := by rw [hηmin, min_eq_left hle]
      have hs2HD : s ≤ 2 * H * D := by
        rw [div_le_div_iff₀ (by positivity) hspos] at hle
        linarith
      have hLDs : L ≤ D * s := by
        have := mul_le_mul_of_nonneg_left hs2HD hspos.le
        nlinarith [hs2]
      rw [hηv]
      have e1 : D ^ 2 / (1 / (2 * H)) = 2 * H * D ^ 2 := by field_simp
      have e2 : 2 * (1 / (2 * H)) * H * L = L := by field_simp
      rw [e1, e2]
      nlinarith [hspos, hD]

end MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss
