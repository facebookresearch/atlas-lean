/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.BregmanGradientMethod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul

/-!
# Tests for the rate of the Bregman gradient method

With the Euclidean distance-generating function `x² / 2` on `ℝ`, the Bregman divergence is half
the squared distance, and the Bregman gradient method with `γ = 1` on the linear function
`x ↦ c x` is the gradient step `x_{t+1} = x_t - c`. For every `N ≥ 1` and every comparison point
`u`, the general rate then gives the classical bound `c x_N - c u ≤ (u - x_0)² / (2 N)`. The page's
theorem applies to the one-point set `X = {p}` in `ℝⁿ`, where the iterates stay at `p`.
-/

namespace MathlibExt.Analysis.Convex.BregmanGradientMethod

open MathlibExt.Analysis.Convex.MirrorDescent (bregman)

/-- The Euclidean distance-generating function `x² / 2` on `ℝ`. -/
private noncomputable def ωE : ℝ → ℝ := fun x => x ^ 2 / 2

/-- The derivative of `ωE` at `x`, the map `v ↦ x v`. -/
private noncomputable def ωE' : ℝ → ℝ →L[ℝ] ℝ := fun x => x • ContinuousLinearMap.id ℝ ℝ

private theorem bregman_ωE (y u : ℝ) : bregman ωE ωE' y u = (u - y) ^ 2 / 2 := by
  simp [bregman, ωE, ωE']
  ring

private theorem hasFDerivAt_ωE (x : ℝ) : HasFDerivAt ωE (ωE' x) x := by
  refine (HasDerivAt.div_const (hasDerivAt_pow 2 x) 2).hasFDerivAt.congr_fderiv ?_
  ext
  norm_num [ωE']

private theorem convexOn_ωE : ConvexOn ℝ Set.univ ωE := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) even_two).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h.congr fun x _ => ?_
  simp [ωE, smul_eq_mul]
  ring

-- In the Euclidean setup the divergence is half the squared distance.
example : bregman ωE ωE' 1 4 = 9 / 2 := by
  rw [bregman_ωE]
  norm_num

-- Gradient descent with step `1` on `x ↦ c x` over `ℝ`, from `a`: the iterates `a - t c` satisfy
-- `c (a - N c) - c u ≤ (u - a)² / 2 / N` for every `u` and every `N ≥ 1`.
example (a c u : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    c * (a - N * c) - c * u ≤ (u - a) ^ 2 / 2 / N := by
  have h := ((bregman_gradient_method_rate_of_subset (X := Set.univ) (S := Set.univ) (ω := ωE)
    (ω' := ωE') (f := fun x => c * x) (f' := fun _ => c • ContinuousLinearMap.id ℝ ℝ) (γ := 1)
    (x := fun t => a - t * c) convexOn_ωE (fun x _ => hasFDerivAt_ωE x) ?_ ?_ zero_le_one
    subset_rfl ?_ (fun _ => Set.mem_univ _) ?_).2 u (Set.mem_univ u) N).2 hN
  · simpa [bregman_ωE] using h
  · refine ((c • ContinuousLinearMap.id ℝ ℝ).toLinearMap.convexOn convex_univ).congr
      fun x _ => ?_
    simp
  · intro x _
    simpa using (hasFDerivAt_id x).const_mul c
  · intro x _ y _
    simp only [bregman_ωE, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg (x - y)]
  · intro t
    refine isMinOn_iff.2 fun v _ => ?_
    simp only [bregman_ωE, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul]
    push_cast
    nlinarith [sq_nonneg (v - (a - t * c) + c)]

-- The page's theorem on the one-point set `{p}` of `ℝⁿ`, with `ω = f = 0` and constant iterates;
-- its relative interior is `{p}` itself.
example {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (N : ℕ) (hN : 1 ≤ N) :
    ∑ _t ∈ Finset.Icc 1 N, ((fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) p -
      (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) p) ≤
      1 * bregman (fun _ => 0) (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) p p := by
  have hX : intrinsicInterior ℝ ({p} : Set (EuclideanSpace ℝ (Fin n))) = {p} :=
    intrinsicInterior_singleton p
  refine ((bregman_gradient_method_rate (X := {p}) (Set.singleton_nonempty p) isCompact_singleton
    (convex_singleton p) (convexOn_const 0 (convex_singleton p))
    (fun _ _ => differentiableAt_const 0) (convexOn_const 0 (convex_singleton p))
    (fun _ _ => differentiableAt_const 0) one_pos ?_ (x := fun _ => p) (fun _ => by simp [hX])
    (fun _ => isMinOn_iff.2 fun v hv => by simp_all) (Set.mem_singleton p)
    (isMinOn_iff.2 fun _ _ => le_rfl)).2 N hN).1
  intro x hx y _
  simp_all [bregman]

end MathlibExt.Analysis.Convex.BregmanGradientMethod
