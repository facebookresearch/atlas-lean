/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.PolyakStep
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Tests for the Polyak step

* On $\frac{h}{2} \|x\|^2$ with $h > 0$, every Polyak step halves $x$, whatever $h$; the smooth
  bound gives $\sum_{t < T} f(x_t) \le 2 h \|x_0\|^2$ and the strongly convex bound gives
  $\|x_t\|^2 \le (3/4)^t \|x_0\|^2$.
* On $|x|$, with the subgradient $1$ at $x \ge 0$ and $-1$ at $x < 0$, one Polyak step reaches $0$.
* On the plane, for $f_i(x) = x_i^2 / 2$ with the gradient $x_i e_i$, $i \in \{0, 1\}$, and the
  common minimizer $0$, the step on $f_i$ halves the coordinate $i$ and keeps the other; the
  stochastic bound gives the mean of the summed gaps at most $2 \|x_0\|^2$.

The quadratic examples assume $h > 0$; the other hypotheses of the rate bounds are proved.
-/

namespace MathlibExtTest.Analysis.Convex.PolyakStep

open Finset Real MathlibExt.Analysis.Convex.PolyakStep
open scoped RealInnerProductSpace

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h : ℝ}

-- The convexity inequality of the quadratic, with the remainder written out.
private lemma quad_identity (x y : E) :
    h / 2 * ‖y‖ ^ 2 = h / 2 * ‖x‖ ^ 2 + ⟪h • x, y - x⟫ + h / 2 * ‖y - x‖ ^ 2 := by
  rw [real_inner_smul_left, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  ring

/-- On $\frac{h}{2} \|x\|^2$ with $h > 0$, every Polyak step halves $x$. -/
example (hh : 0 < h) (x : E) :
    polyakStep (fun x => h / 2 * ‖x‖ ^ 2) (fun x => h • x) (h / 2 * ‖(0 : E)‖ ^ 2) x =
      (1 / 2 : ℝ) • x := by
  by_cases hx : x = 0
  · simp [polyakStep, hx]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hc : (h / 2 * ‖x‖ ^ 2 - h / 2 * ‖(0 : E)‖ ^ 2) / ‖h • x‖ ^ 2 * h = 1 / 2 := by
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
    ring
  calc polyakStep (fun x => h / 2 * ‖x‖ ^ 2) (fun x => h • x) (h / 2 * ‖(0 : E)‖ ^ 2) x
      = x - ((h / 2 * ‖x‖ ^ 2 - h / 2 * ‖(0 : E)‖ ^ 2) / ‖h • x‖ ^ 2 * h) • x := by
        simp only [polyakStep, smul_smul]
    _ = (1 / 2 : ℝ) • x := by
        rw [hc, sub_eq_iff_eq_add, ← add_smul]
        norm_num

/-- On $\frac{h}{2} \|x\|^2$ with $h > 0$, the smooth bound gives
$\sum_{t < T} f(x_t) \le 2 h \|x_0\|^2$ and the strongly convex bound gives
$\|x_t\|^2 \le (3/4)^t \|x_0\|^2$. -/
example (hh : 0 < h) (x₀ : E) (T : ℕ) :
    ∑ t ∈ range T, (h / 2 * ‖polyakIterate (fun x => h / 2 * ‖x‖ ^ 2) (fun x => h • x)
        (h / 2 * ‖(0 : E)‖ ^ 2) x₀ t‖ ^ 2 - h / 2 * ‖(0 : E)‖ ^ 2) ≤ 2 * h * ‖x₀ - 0‖ ^ 2 ∧
      ‖polyakIterate (fun x => h / 2 * ‖x‖ ^ 2) (fun x => h • x) (h / 2 * ‖(0 : E)‖ ^ 2) x₀ T -
          0‖ ^ 2 ≤ (3 / 4) ^ T * ‖x₀ - 0‖ ^ 2 := by
  have hsub : ∀ x y : E, h / 2 * ‖x‖ ^ 2 + ⟪h • x, y - x⟫ ≤ h / 2 * ‖y‖ ^ 2 := fun x y => by
    rw [quad_identity (h := h) x y]
    nlinarith [sq_nonneg ‖y - x‖]
  have hsmooth : ∀ x y : E,
      h / 2 * ‖y‖ ^ 2 ≤ h / 2 * ‖x‖ ^ 2 + ⟪h • x, y - x⟫ + h / 2 * ‖y - x‖ ^ 2 :=
    fun x y => (quad_identity x y).le
  have hstrong : ∀ x y : E,
      h / 2 * ‖x‖ ^ 2 + ⟪h • x, y - x⟫ + h / 2 * ‖y - x‖ ^ 2 ≤ h / 2 * ‖y‖ ^ 2 :=
    fun x y => (quad_identity x y).ge
  have hmin : ∀ x : E, h / 2 * ‖(0 : E)‖ ^ 2 ≤ h / 2 * ‖x‖ ^ 2 := fun x => by
    rw [norm_zero]
    nlinarith [sq_nonneg ‖x‖]
  refine ⟨(smooth_rate (g := fun x => h • x) hh hsub hsmooth hmin x₀ T).1, ?_⟩
  have := strongly_convex_rate (g := fun x => h • x) hh hh hstrong hsmooth hmin x₀ T
  have hq : 1 - h / (4 * h) = 3 / 4 := by field_simp; norm_num
  rwa [hq] at this

end Quadratic

/-- On $|x|$, with the subgradient $1$ at $x \ge 0$ and $-1$ at $x < 0$, the convexity inequality
holds and one Polyak step reaches the minimizer $0$. -/
example (x : ℝ) :
    (∀ a b : ℝ, |a| + ⟪(if 0 ≤ a then 1 else -1 : ℝ), b - a⟫ ≤ |b|) ∧
      polyakStep (fun a : ℝ => |a|) (fun a => if 0 ≤ a then 1 else -1) |(0 : ℝ)| x = 0 := by
  refine ⟨fun a b => ?_, ?_⟩
  · simp only [RCLike.inner_apply, conj_trivial]
    split_ifs with ha
    · rw [abs_of_nonneg ha]
      linarith [le_abs_self b]
    · rw [abs_of_neg (not_le.1 ha)]
      linarith [neg_abs_le b]
  · simp only [polyakStep, abs_zero, sub_zero]
    split_ifs with hx
    · rw [abs_of_nonneg hx]
      simp
    · rw [abs_of_neg (not_le.1 hx)]
      simp

section Plane

-- The coordinate functions `x_i ^ 2 / 2` on the plane.
private noncomputable def fp (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x k ^ 2 / 2

-- Their gradients `x_i e_i`.
private noncomputable def gp (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k (x k)

-- The pairing of a gradient with a vector.
private lemma inner_gp (k : Fin 2) (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪gp k x, v⟫ = x k * v k := by
  simp [gp, EuclideanSpace.inner_single_left]

-- One coordinate squared is at most the squared norm.
private lemma sq_le_norm_sq (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) : v k ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ k) |>.trans_eq'
    (by rw [Real.norm_eq_abs, sq_abs])

/-- The step on $f_i$ halves the coordinate $i$ and keeps the other. -/
example (k j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    polyakStep (fp k) (gp k) (fp k 0) x j = if j = k then x k / 2 else x j := by
  have hn : ‖gp k x‖ ^ 2 = x k ^ 2 := by
    rw [gp, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  have hgj : gp k x j = if j = k then x k else 0 := by
    simp [gp, EuclideanSpace.single]
  rw [polyakStep, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hn, hgj]
  simp only [fp, PiLp.zero_apply]
  split_ifs with hji
  · subst hji
    by_cases hx : x j = 0
    · simp [hx]
    · field_simp
      ring
  · simp

/-- For $f_0$ and $f_1$ with the common minimizer $0$, the mean over $T$ independent uniform draws
of the summed gaps of $F = (f_0 + f_1)/2$ is at most $2 \|x_0\|^2$. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    ((Fintype.card (Fin 2) : ℝ)⁻¹) ^ T * ∑ ω : Fin T → Fin 2, ∑ t ∈ range T,
        ((Fintype.card (Fin 2) : ℝ)⁻¹ *
            ∑ k, fp k (stochasticIterate fp gp (fun k => fp k 0) x₀ (List.ofFn ω) t) -
          (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ k, fp k 0) ≤ 2 * 1 * ‖x₀ - 0‖ ^ 2 := by
  have hsub : ∀ k x y, fp k x + ⟪gp k x, y - x⟫ ≤ fp k y := fun k x y => by
    rw [inner_gp, PiLp.sub_apply]
    simp only [fp]
    nlinarith [sq_nonneg (y k - x k)]
  have hsmooth : ∀ k x y, fp k y ≤ fp k x + ⟪gp k x, y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 :=
    fun k x y => by
      rw [inner_gp]
      have := sq_le_norm_sq k (y - x)
      rw [PiLp.sub_apply] at this ⊢
      simp only [fp]
      nlinarith
  have hmin : ∀ k x, fp k 0 ≤ fp k x := fun k x => by
    simp only [fp, PiLp.zero_apply]
    nlinarith [sq_nonneg (x k)]
  exact (stochastic_rate one_pos hsub hsmooth hmin).2 x₀ T

end Plane

end MathlibExtTest.Analysis.Convex.PolyakStep
