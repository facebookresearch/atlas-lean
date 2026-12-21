/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul

/-!
# Tests for the small-loss regret of online gradient descent

* The losses $f_t(x) = x^2$ on $\mathbb{R}$, which are $2$-smooth, satisfy the hypotheses; against
  the comparator $0$, of loss $0$, with the step $1/4$ the regret is at most $4x_0^2$, and with the
  tuned step it is at most $4D^2$.
* The tuned step is $1/(2H)$ when $L = 0$, and $1$ for $H = 1/2$, $D = 1$ and $L = 1$.
-/

namespace MathlibExtTest.Analysis.Convex.OnlineGradientDescentSmallLoss

open Finset MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss

private theorem gradient_sq : gradient (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
  funext x
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact h.hasGradientAt'.gradient

private theorem lipschitz_two_mul : LipschitzWith ⟨2, by norm_num⟩ (fun x : ℝ => 2 * x) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_two]
    exact le_rfl

-- `f t x = x²`, comparator `0`, step `1/4`: the regret is at most `4 x₀²`.
example (x0 : ℝ) (T : ℕ) :
    ∑ t ∈ range T, ((ogdIter id (fun _ => gradient (fun x : ℝ => x ^ 2)) (1 / 4) x0 t) ^ 2 - 0 ^ 2)
      ≤ 4 * x0 ^ 2 := by
  have h := regret_le_of_smooth_nonneg (proj := id) (f := fun (_ : ℕ) (x : ℝ) => x ^ 2) (H := 2)
    (η := 1 / 4) (by norm_num) (fun _ => even_two.convexOn_pow) (fun _ => by fun_prop)
    (fun _ => by rw [gradient_sq]; exact lipschitz_two_mul) (fun _ x => sq_nonneg x)
    (by norm_num) (by norm_num) LipschitzWith.id 0 rfl x0 T
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at h
  norm_num at h ⊢
  linarith

-- The same losses with the tuned step: the regret is at most `4 D²` when `L = 0`.
example (x0 D : ℝ) (hD : 0 < D) (hx0 : |x0| ≤ D) (T : ℕ) :
    ∑ t ∈ range T,
        ((ogdIter id (fun _ => gradient (fun x : ℝ => x ^ 2)) (tunedStep 2 D 0) x0 t) ^ 2 - 0 ^ 2)
      ≤ 4 * D ^ 2 := by
  have h := regret_le_tunedStep (proj := id) (f := fun (_ : ℕ) (x : ℝ) => x ^ 2) (H := 2) (L := 0)
    (by norm_num) (fun _ => even_two.convexOn_pow) (fun _ => by fun_prop)
    (fun _ => by rw [gradient_sq]; exact lipschitz_two_mul) (fun _ x => sq_nonneg x)
    LipschitzWith.id 0 rfl x0 hD (by simpa using hx0) T (by simp)
  norm_num at h ⊢
  linarith

example (H D : ℝ) : tunedStep H D 0 = 1 / (2 * H) := by simp [tunedStep]

example : tunedStep (1 / 2) 1 1 = 1 := by norm_num [tunedStep]

end MathlibExtTest.Analysis.Convex.OnlineGradientDescentSmallLoss
