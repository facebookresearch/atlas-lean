/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Strongly convex minimizers

Derivative-free companions to the gradient form in
`MathlibExt.Analysis.Convex.GradientDescentStronglyConvex`: a strongly
convex function plus a convex one keeps the modulus, quadratic growth at
a minimizer of a strongly convex function, and one-strong convexity of
half the squared distance to a center on every convex set in a real
inner product space.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Convex.StrongConvexMinimizer

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

section StrongConvex

variable [NormedSpace ℝ E]

/-- If one function is strongly convex with that modulus on the set and the
other is convex on the set, then their sum is strongly convex with that
modulus on the set. -/
theorem strongConvexOn_add_convexOn {f g : E → ℝ} {K : Set E} {μ : ℝ}
    (hf : StrongConvexOn K μ f) (hg : ConvexOn ℝ K g) :
    StrongConvexOn K μ (f + g) := by
  have h := UniformConvexOn.add hf hg.uniformConvexOn_zero
  have hφ : (fun r => μ / 2 * r ^ 2) + 0 = fun r => μ / 2 * r ^ 2 := by
    funext r
    simp
  rw [StrongConvexOn, ← hφ]
  exact h

/-- Quadratic growth at a minimizer, derivative-free: if the function is
strongly convex on the set with the named modulus and the point in the
set minimizes it there, then the value at the minimizer plus half the
modulus times the squared distance is at most the value at any other
point of the set. -/
theorem add_sq_le_of_isMinOn {K : Set E} {μ : ℝ} {f : E → ℝ} (hf : StrongConvexOn K μ f)
    {x y : E} (hx : x ∈ K) (hmin : IsMinOn f K x) (hy : y ∈ K) :
    f x + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  obtain ⟨hK, hsec⟩ := hf
  rw [isMinOn_iff] at hmin
  rcases le_total μ 0 with hμ0 | hμnn
  · have hμ2 : μ / 2 ≤ 0 := by linarith [hμ0]
    have hW : μ / 2 * ‖y - x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hμ2 (sq_nonneg _)
    have hxy : f x ≤ f y := hmin y hy
    linarith
  · set C := μ / 2 * ‖y - x‖ ^ 2 with hCdef
    have hCnn : 0 ≤ C := by
      rw [hCdef]
      exact mul_nonneg (div_nonneg hμnn (by norm_num)) (sq_nonneg _)
    have hmem : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x + t • y ∈ K := by
      intro t ht0 _
      have ha : 0 ≤ 1 - t := by linarith
      have hab : (1 - t) + t = 1 := by ring
      exact (convex_iff_add_mem.mp hK) hx hy ha ht0.le hab
    have key : ∀ t : ℝ, 0 < t → t < 1 → C * (1 - t) ≤ f y - f x := by
      intro t ht0 ht1
      have ha : 0 ≤ 1 - t := by linarith
      have hab : (1 - t) + t = 1 := by ring
      have h1 := hsec hx hy ha ht0.le hab
      simp only [smul_eq_mul] at h1
      rw [norm_sub_rev] at h1
      rw [← hCdef] at h1
      have h2 := hmin _ (hmem t ht0 ht1)
      have h5 : 0 ≤ f y - f x - C + t * C := by
        by_contra hc
        push Not at hc
        have hneg := mul_neg_of_pos_of_neg ht0 hc
        linarith [hneg]
      linarith
    by_contra hcon
    push Not at hcon
    have hδpos : 0 < C - (f y - f x) := by linarith
    by_cases hC0 : C = 0
    · have hkey := key (1 / 2) (by norm_num) (by norm_num)
      rw [hC0] at hkey
      simp only [zero_mul] at hkey
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hCnn (Ne.symm hC0)
      set δ := C - (f y - f x)
      set tstar := δ / (C + δ + 1) with htdef
      have hdenom : 0 < C + δ + 1 := by linarith
      have ht0 : 0 < tstar := by rw [htdef]; exact div_pos hδpos hdenom
      have ht1 : tstar < 1 := by
        rw [htdef, div_lt_one hdenom]
        linarith
      have hsmall : C * tstar < δ := by
        have h1 : C * tstar = C * δ / (C + δ + 1) := by
          rw [htdef]
          exact (mul_div_assoc _ _ _).symm
        rw [h1, div_lt_iff₀ hdenom]
        nlinarith [sq_nonneg δ, hδpos]
      have hkey := key tstar ht0 ht1
      linarith [hkey, hsmall]

end StrongConvex

section Euclidean

variable [InnerProductSpace ℝ E]

/-- In a real inner product space, half the squared distance to a center is
one-strongly-convex on every convex set. -/
theorem strongConvexOn_half_sq_dist (x0 : E) {K : Set E} (hK : Convex ℝ K) :
    StrongConvexOn K 1 (fun x => ‖x - x0‖ ^ 2 / 2) := by
  have hdecomp : (fun x => ‖x - x0‖ ^ 2 / 2) =
      (fun x => ‖x‖ ^ 2 / 2) + fun x => -⟪x, x0⟫_ℝ + ‖x0‖ ^ 2 / 2 := by
    funext x
    simp only [Pi.add_apply]
    rw [norm_sub_sq_real]
    ring
  rw [hdecomp]
  apply strongConvexOn_add_convexOn
  · simp only [strongConvexOn_iff_convex]
    have hzero : (fun x : E => ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext x
      ring
    rw [hzero]
    exact convexOn_const 0 hK
  · refine ⟨hK, fun y hy z hz a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hexp : (⟪a • y + b • z, x0⟫_ℝ) = a * ⟪y, x0⟫_ℝ + b * ⟪z, x0⟫_ℝ := by
      simp [inner_add_left, inner_smul_left]
    have hlin : -⟪a • y + b • z, x0⟫_ℝ + ‖x0‖ ^ 2 / 2 =
        a * (-⟪y, x0⟫_ℝ + ‖x0‖ ^ 2 / 2) + b * (-⟪z, x0⟫_ℝ + ‖x0‖ ^ 2 / 2) := by
      rw [hexp]
      have hrw : a * (-⟪y, x0⟫_ℝ + ‖x0‖ ^ 2 / 2) + b * (-⟪z, x0⟫_ℝ + ‖x0‖ ^ 2 / 2) =
          -(a * ⟪y, x0⟫_ℝ + b * ⟪z, x0⟫_ℝ) + (a + b) * (‖x0‖ ^ 2 / 2) := by
        ring
      rw [hrw, hab]
      ring
    linarith [hlin]

end Euclidean

end MathlibExt.Analysis.Convex.StrongConvexMinimizer
