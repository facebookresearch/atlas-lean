/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Sharp Euclidean bounds from coordinate derivatives

Coordinate bounds restrict a linear functional at each standard basis vector. The Euclidean norm of
the vector $w$ of bounds controls the derivative, and affine functions show that, given
$|f(0)|\le c$, the number $c+R\|w\|_2$ is the sharp value bound on the open ball about zero of
radius $R>0$, for $c\ge0$.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace CoordinateGradientBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => (fun i : ι => EuclideanSpace.single i (1 : ℝ))

private theorem coord (w : E) (i : ι) : InnerProductSpace.toDual ℝ E w (e i) = w i := by
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]

/-- **Largest Euclidean operator norm for prescribed coordinate bounds.**
Let $w=(w_i)$ be a nonnegative vector in a finite-dimensional real coordinate space with its
Euclidean norm. Among real linear functionals $L$ with $|L(e_i)|\le w_i$ for every standard
basis vector $e_i$, the largest operator norm equals $\|w\|_2$.

Source: a planar derivative bound is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise 8.4.3(a), p. 50, with
both coordinate bounds equal to one. The exact maximum for arbitrary bounds is derived here. -/
theorem greatest_dual_norm {w : E} (hw : ∀ i, 0 ≤ w i) :
    IsGreatest {t : ℝ | ∃ L : E →L[ℝ] ℝ, (∀ i, |L (e i)| ≤ w i) ∧ ‖L‖ = t} ‖w‖ := by
  refine ⟨⟨InnerProductSpace.toDual ℝ E w, fun i => ?_, (InnerProductSpace.toDual ℝ E).norm_map w⟩,
    ?_⟩
  · rw [coord, abs_of_nonneg (hw i)]
  · rintro _ ⟨L, hL, rfl⟩
    let v := (InnerProductSpace.toDual ℝ E).symm L
    have hv (i : ι) : v i = L (e i) := by
      rw [← coord v i]; simp [v]
    have hs : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_le_sum; intro i _
      rw [hv]; exact sq_le_sq.mpr (by simpa [abs_of_nonneg (hw i)] using hL i)
    rw [show ‖v‖ = ‖L‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map L] at hs
    nlinarith [norm_nonneg L, norm_nonneg w]

/-- **Coordinate bounds control increments on convex Euclidean sets.**
Let $f$ be real-valued and differentiable at each point of a convex set $S$ in finite-dimensional
Euclidean space. If the absolute value of its derivative in coordinate $i$ is at most $w_i\ge0$
everywhere on $S$, then $|f(y)-f(x)|\le\|w\|_2\,\|y-x\|_2$ for all $x,y\in S$.

Source: a value bound on the unit disk is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise 8.4.3(b), p. 50.
The two-point estimate on convex sets with distinct coordinate bounds is derived here. -/
theorem increment_le {w : E} (hw : ∀ i, 0 ≤ w i) {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ S, ∀ i, |fderiv ℝ f x (e i)| ≤ w i) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |f y - f x| ≤ ‖w‖ * ‖y - x‖ :=
  hS.norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => (greatest_dual_norm hw).2 ⟨fderiv ℝ f z, hp z hz, rfl⟩) hx hy

/-- **Least uniform value bound on an open Euclidean ball.**
Let $R>0$, $c\ge0$, and let all coordinates of $w$ be nonnegative. Consider real functions on
the open Euclidean ball of radius $R$ about zero that are differentiable there, satisfy
$|f(0)|\le c$, and have coordinate derivatives bounded in absolute value by $w_i$. The least
upper bound of all $|f(x)|$, over these functions and all points of the ball, is $c+R\|w\|_2$.

Source: the case $R=c=1$ with unit coordinate bounds in the plane is posed as an exercise
in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise 8.4.3(b),
p. 50. The least universal bound, including arbitrary radii and bounds, is derived here. -/
theorem value_isLUB {w : E} (hw : ∀ i, 0 ≤ w i) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) :
    IsLUB {t : ℝ | ∃ f : E → ℝ, |f 0| ≤ c ∧ (∀ x ∈ ball 0 R, DifferentiableAt ℝ f x) ∧
      (∀ x ∈ ball 0 R, ∀ i, |fderiv ℝ f x (e i)| ≤ w i) ∧ ∃ x ∈ ball 0 R, |f x| = t}
      (c + R * ‖w‖) := by
  constructor
  · rintro _ ⟨f, h₀, hd, hp, x, hx, rfl⟩
    have hi := increment_le hw (convex_ball 0 R) hd hp (mem_ball_self hR) hx
    rw [sub_zero] at hi
    calc |f x| ≤ |f 0| + |f x - f 0| := by simpa [add_comm] using abs_sub_le (f x) (f 0) 0
         _ ≤ _ := add_le_add h₀ (hi.trans (by
           simpa only [mul_comm R] using mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le
             (norm_nonneg w)))
  · intro M hM
    let L := InnerProductSpace.toDual ℝ E w
    let F := fun x : E => c + L x
    have hd (x : E) : HasFDerivAt F L x := L.hasFDerivAt.const_add c
    have hbound : ball (0 : E) R ⊆ {x | |F x| ≤ M} := by
      intro x hx; apply hM
      refine ⟨F, ?_, fun z _ => (hd z).differentiableAt, fun z _ i => ?_, x, hx, rfl⟩
      · simp [F, abs_of_nonneg hc]
      · rw [(hd z).fderiv, coord, abs_of_nonneg (hw i)]
    have H := closure_minimal hbound (isClosed_le ((continuous_const.add L.continuous).abs)
      continuous_const)
    rw [closure_ball 0 hR.ne'] at H
    by_cases hz : w = 0
    · subst w; have h := H (mem_closedBall_self hR.le); simpa [F, abs_of_nonneg hc] using h
    have hn := norm_pos_iff.mpr hz
    let x := (R / ‖w‖) • w
    have hx : x ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hn),
        div_mul_cancel₀ _ hn.ne']
    have Hx : |F x| ≤ M := H hx
    have he : F x = c + R * ‖w‖ := by
      simp only [F, L, x, InnerProductSpace.toDual_apply_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp
    rw [he, abs_of_nonneg (add_nonneg hc (mul_nonneg hR.le hn.le))] at Hx; exact Hx

end CoordinateGradientBounds
