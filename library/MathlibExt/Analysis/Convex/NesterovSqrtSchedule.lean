/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module
import MathlibExt.Analysis.Convex.AcceleratedGradient
import MathlibExt.Analysis.Convex.GradientDescent

/-!
# Nesterov's accelerated gradient method with the square-root schedule

For a convex differentiable function on a real Hilbert space with a minimizer and a
`β`-Lipschitz gradient (`β > 0`), the one-based square-root schedule of Bubeck's
Theorem 3.19 yields `f (y t) - f u ≤ 2 * β * ‖x 1 - u‖ ^ 2 / t ^ 2` for `t ≥ 1`.
The proof uses `accelerated_lyapunov_le` with weights `A k = l k ^ 2 / β` and the
reindexed auxiliary point from Bubeck's equation (3.26). The index `t = 1` uses
`MetaMathlibExt.gradientDescent_descent_lemma` at the minimizer.

## References

* Sébastien Bubeck, *Convex Optimization: Algorithms and Complexity*, Foundations and Trends in
  Machine Learning 8(3–4), 2015, §3.7.2, Theorem 3.19 and equation (3.26), pp. 293–295.
  https://arxiv.org/abs/1405.4980
* Ashia C. Wilson, Ben Recht and Michael I. Jordan, *A Lyapunov Analysis of Accelerated Methods
  in Optimization*, Journal of Machine Learning Research 22 (2021), 1–34, equations (21) and
  (23), Proposition 7 and the gradient step (27), for the Lyapunov bound reused here.
  https://jmlr.org/papers/v22/20-195.html
-/

public section

namespace MathlibExt.Analysis.Convex.AcceleratedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Nesterov's accelerated gradient method for smooth convex functions.** Let `f` be convex
and differentiable on a real Hilbert space, let `u` be a global minimizer, and suppose the gradient
is `β`-Lipschitz with `β > 0`. Use the weights `l 0 = 0` and
`l (t + 1) = (1 + √(1 + 4 * l t ^ 2)) / 2`, taking the nonnegative square root.
Starting from an arbitrary `x 1 = y 1`, for each `t ≥ 1` set `γ = (1 - l t) / l (t + 1)`,
`y (t + 1) = x t - (1 / β) • gradient f (x t)`, and
`x (t + 1) = (1 - γ) • y (t + 1) + γ • y t`. Then for every `t ≥ 1`, including the initial
point, `f (y t) - f u ≤ 2 * β * ‖x 1 - u‖ ^ 2 / (t : ℝ) ^ 2`. The points `x 0` and `y 0`
are unused.

Source: Sébastien Bubeck, *Convex Optimization: Algorithms and Complexity*, §3.7.2,
Theorem 3.19 (the Euclidean case, here extended to real Hilbert spaces). -/
theorem nesterov_sqrt_schedule_rate {f : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (hconvex : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hsmooth : LipschitzWith ⟨β, hβ.le⟩ (gradient f)) {u : E} (hmin : IsMinOn f Set.univ u)
    {l : ℕ → ℝ} (hl₀ : l 0 = 0) (hl : ∀ k, l (k + 1) = (1 + √(1 + 4 * l k ^ 2)) / 2)
    {x y : ℕ → E} (hinit : x 1 = y 1)
    (hy : ∀ t ≥ 1, y (t + 1) = x t - (1 / β) • gradient f (x t))
    (hx : ∀ t ≥ 1, let γ := (1 - l t) / l (t + 1)
      x (t + 1) = (1 - γ) • y (t + 1) + γ • y t)
    {t : ℕ} (ht : 1 ≤ t) : f (y t) - f u ≤ 2 * β * ‖x 1 - u‖ ^ 2 / (t : ℝ) ^ 2 := by
  have hl₁ : l 1 = 1 := by norm_num [hl 0, hl₀]
  have hl_nonneg (k : ℕ) : 0 ≤ l k := by
    cases k with
    | zero => simp [hl₀]
    | succ k => rw [hl k]; positivity
  have hl_sq (k : ℕ) : l (k + 1) ^ 2 - l (k + 1) = l k ^ 2 := by
    rw [hl k]
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * l k ^ 2)]
  have hl_lower (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ l (k + 1) := by
    induction k with
    | zero => norm_num [hl₁]
    | succ k ih =>
      have hsqrt : 2 * l (k + 1) ≤ √(1 + 4 * l (k + 1) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith only)
      rw [hl (k + 1), Nat.cast_succ]
      linarith only [ih, hsqrt]
  let A (k : ℕ) : ℝ := l k ^ 2 / β
  let z (k : ℕ) : E := y (k + 1) + l (k + 1) • (x (k + 1) - y (k + 1))
  have hA₀ : A 0 = 0 := by simp [A, hl₀]
  have hA_sub (k : ℕ) : A (k + 1) - A k = l (k + 1) / β := by
    simp only [A, ← sub_div]
    rw [show l (k + 1) ^ 2 - l k ^ 2 = l (k + 1) by linarith only [hl_sq k]]
  have hA_mono (k : ℕ) : A k ≤ A (k + 1) := by
    rw [← sub_nonneg, hA_sub]
    exact div_nonneg (hl_nonneg _) hβ.le
  have hA_step (k : ℕ) : β * (A (k + 1) - A k) ^ 2 ≤ A (k + 1) := by
    rw [hA_sub]
    dsimp only [A]
    apply le_of_eq
    field_simp
  have hcouple (k : ℕ) :
      A (k + 1) • x (k + 1) = A k • y (k + 1) + (A (k + 1) - A k) • z k := by
    have hscale : (l (k + 1) / β) * l (k + 1) = A (k + 1) := by
      simp only [A, div_mul_eq_mul_div, pow_two]
    have hsum : A k + l (k + 1) / β = A (k + 1) := by linarith only [hA_sub k]
    simp only [z]
    rw [hA_sub, smul_add, smul_smul, hscale, smul_sub, ← add_assoc, ← add_smul, hsum]
    abel
  have hdual (k : ℕ) : z (k + 1) = z k - (A (k + 1) - A k) • gradient f (x (k + 1)) := by
    let γ := (1 - l (k + 1)) / l (k + 1 + 1)
    have hγ : l (k + 1 + 1) * γ = 1 - l (k + 1) := by
      have hpos : 0 < l (k + 1 + 1) := lt_of_lt_of_le (by positivity) (hl_lower (k + 1))
      dsimp only [γ]
      field_simp
    have hx' : x (k + 1 + 1) = (1 - γ) • y (k + 1 + 1) + γ • y (k + 1) :=
      hx (k + 1) (by omega)
    have hmom : l (k + 1 + 1) • (x (k + 1 + 1) - y (k + 1 + 1)) =
        (1 - l (k + 1)) • (y (k + 1) - y (k + 1 + 1)) := by
      rw [hx', ← hγ]
      module
    calc
      z (k + 1) = y (k + 1 + 1) + (1 - l (k + 1)) • (y (k + 1) - y (k + 1 + 1)) := by
        simpa only [z] using congrArg (y (k + 1 + 1) + ·) hmom
      _ = y (k + 1) + l (k + 1) • (y (k + 1 + 1) - y (k + 1)) := by module
      _ = _ := by
        simp only [z]
        rw [hy (k + 1) (by omega), hA_sub]
        module
  have hz₀ : z 0 = x 1 := by simp [z, hinit]
  have hgap (k : ℕ) : A k * (f (y (k + 1)) - f u) ≤ ‖x 1 - u‖ ^ 2 / 2 := by
    have h := accelerated_lyapunov_le hβ hconvex hdiff hsmooth u (A := A)
      (x := x) (y := fun i => y (i + 1)) (z := z) (by rw [hA₀]) hA_mono hA_step
      hcouple (fun i => hy (i + 1) (by omega)) hdual k
    simp only [hA₀, hz₀, zero_mul, zero_add] at h
    linarith only [h, sq_nonneg ‖z k - u‖]
  match t with
  | 0 => omega
  | 1 =>
    have hlocal : IsLocalMin f u := hmin.isLocalMin Filter.univ_mem
    have hzero : HasGradientAt f 0 u := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero, ← hlocal.fderiv_eq_zero]
      exact (hdiff u).hasFDerivAt
    have h := MetaMathlibExt.gradientDescent_descent_lemma hβ.le hdiff hsmooth u (x 1 - u)
    rw [show u + (x 1 - u) = x 1 by abel, hzero.gradient, inner_zero_left, add_zero] at h
    simp only [← hinit, Nat.cast_one, one_pow, div_one]
    nlinarith only [h, mul_nonneg hβ.le (sq_nonneg ‖x 1 - u‖)]
  | k + 2 =>
    have ht' : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; rfl
    have hweight : ((k + 2 : ℕ) : ℝ) ^ 2 / (4 * β) ≤ A (k + 1) := by
      rw [ht', ← div_div, ← (by norm_num : (2 : ℝ) ^ 2 = 4), ← div_pow]
      exact div_le_div_of_nonneg_right (by gcongr; exact hl_lower k) hβ.le
    have hnonneg : 0 ≤ f (y (k + 2)) - f u := sub_nonneg.mpr (hmin (Set.mem_univ _))
    have hbound := (mul_le_mul_of_nonneg_right hweight hnonneg).trans (hgap (k + 1))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * β)] at hbound
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hbound]

end MathlibExt.Analysis.Convex.AcceleratedGradient
