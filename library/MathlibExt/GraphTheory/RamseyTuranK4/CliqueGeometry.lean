/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Geometric obstructions to cliques

The squared norm of a sum of three points rules out three long edges inside the unit ball.
The squared distance between two midpoints rules out a four-cycle of short cross edges
with two long diagonals.
-/

namespace MathlibExt.GraphTheory.RamseyTuranK4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **No triangle of long edges.** If $x,y,z$ lie in the closed unit ball of a real inner
product space and $\mu\le 1/4$, their three distances cannot all exceed $2-\mu$. -/
public theorem not_longTriangle {x y z : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    {μ : ℝ} (hm : μ ≤ 1 / 4) (hxy : 2 - μ < dist x y) (hxz : 2 - μ < dist x z) :
    ¬ 2 - μ < dist y z := by
  intro hyz
  have hs := sq_nonneg ‖x + y + z‖
  have hsq {a b : E} (hh : 2 - μ < dist a b) : (7 / 4 : ℝ) ^ 2 < ‖a - b‖ ^ 2 := by
    rw [dist_eq_norm] at hh
    exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have hab := hsq hxy
  have hac := hsq hxz
  have hbc := hsq hyz
  simp only [norm_add_sq_real, inner_add_left, norm_sub_sq_real] at hs hab hac hbc
  nlinarith only [hs, hab, hac, hbc, pow_le_pow_left₀ (norm_nonneg x) hx 2,
    pow_le_pow_left₀ (norm_nonneg y) hy 2, pow_le_pow_left₀ (norm_nonneg z) hz 2]

/-- **No four short cross edges with two long diagonals.** In a real inner product space let
$0<\mu\le 1/4$. If the pairs $(x,x')$ and $(y,y')$ both have distance greater than $2-\mu$,
not all four cross distances can be less than $\sqrt{2}-\mu$. -/
public theorem not_shortCross {x x' y y' : E} {μ : ℝ} (hμ : 0 < μ) (hm : μ ≤ 1 / 4)
    (hx : 2 - μ < dist x x') (hy : 2 - μ < dist y y')
    (hxy : dist x y < √2 - μ) (hxy' : dist x y' < √2 - μ)
    (hx'y : dist x' y < √2 - μ) : ¬ dist x' y' < √2 - μ := by
  intro hx'y'
  have long {a b : E} (h : 2 - μ < dist a b) : (2 - μ) ^ 2 < ‖a - b‖ ^ 2 := by
    rw [dist_eq_norm] at h
    exact pow_lt_pow_left₀ h (by linarith) (by decide)
  have short {a b : E} (h : dist a b < √2 - μ) : ‖a - b‖ ^ 2 < (√2 - μ) ^ 2 := by
    rw [dist_eq_norm] at h
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
  have hgap : (5 / 4 : ℝ) < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hnum : 0 < μ * (8 * √2 - 8 - 2 * μ) := mul_pos hμ (by linarith)
  have hnorm := sq_nonneg ‖(x + x') - (y + y')‖
  have hsum := add_lt_add (add_lt_add (short hxy) (short hxy'))
    (add_lt_add (short hx'y) (short hx'y'))
  have hdiag := add_lt_add (long hx) (long hy)
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right]
    at hnorm hsum hdiag
  nlinarith only [hnum, hnorm, hsum, hdiag, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end MathlibExt.GraphTheory.RamseyTuranK4
