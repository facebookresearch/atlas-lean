/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Piecewise

/-!
# Joint control from bounds on the coordinate derivatives

Replace one coordinate at a time. Only a one-variable mean value bound is needed at each step;
there is no continuity hypothesis on the partial derivatives and no use of a total derivative.
-/

public section

open Set Function
open scoped NNReal

namespace CoordinateLipschitz

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : (ι → ℝ) → F} {M : ι → ℝ≥0}

private theorem step_bound {g : ℝ → F} (m : ℝ) (hg : Differentiable ℝ g)
    (hb : ∀ t, ‖deriv g t‖ ≤ m) (u v : ℝ) : dist (g u) (g v) ≤ m * dist u v := by
  simpa only [dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hg t) (fun t _ => hb t) (mem_univ v) (mem_univ u)

/-- **A weighted coordinate bound from bounded slice derivatives.**
Let $f$ map a finite Cartesian power of the real line into a real normed space. Suppose each
coordinate slice, obtained by fixing the other coordinates, is everywhere differentiable and
its derivative in coordinate $i$ has norm at most $M_i\ge0$. Then the distance between $f(x)$
and $f(y)$ is at most $\sum_i M_i|x_i-y_i|$ for every $x,y$. No joint differentiability is
required.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.5, p. 50. The source asks for continuity of a planar scalar function under a
common bound; the weighted estimate over finitely many coordinates and the normed-space
codomain are derived here. -/
theorem dist_le_sum_of_bounded_coordinate_derivs
    (hd : ∀ z i, Differentiable ℝ (fun t => f (update z i t)))
    (hb : ∀ z i t, ‖deriv (fun u => f (update z i u)) t‖ ≤ M i) (x y : ι → ℝ) :
    dist (f x) (f y) ≤ ∑ i, (M i : ℝ) * dist (x i) (y i) := by
  have H (s : Finset ι) : dist (f (s.piecewise x y)) (f y) ≤
      ∑ i ∈ s, (M i : ℝ) * dist (x i) (y i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      let z := s.piecewise x y
      have hz : z i = y i := Finset.piecewise_eq_of_notMem _ _ _ his
      have hstep := step_bound (M i) (hd z i) (hb z i) (x i) (z i)
      rw [update_eq_self, hz] at hstep
      rw [Finset.piecewise_insert, Finset.sum_insert his]
      exact (dist_triangle _ (f z) _).trans (add_le_add hstep ih)
  simpa using H Finset.univ

/-- **A Lipschitz constant obtained by summing coordinate derivative bounds.**
For a function from a finite real coordinate space with the maximum norm to a real normed space,
suppose every coordinate slice is differentiable everywhere, and the derivative norm on every
slice in coordinate $i$ is bounded by $M_i\ge0$. Then the whole function is Lipschitz with
constant $\sum_i M_i$, even if the coordinate derivatives are not continuous.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.5, p. 50. The quantitative finite-coordinate conclusion for a normed-space target
is derived here; the source asks for joint continuity in two real coordinates. -/
theorem lipschitzWith_sum_of_bounded_coordinate_derivs
    (hd : ∀ z i, Differentiable ℝ (fun t => f (update z i t)))
    (hb : ∀ z i t, ‖deriv (fun u => f (update z i u)) t‖ ≤ M i) : LipschitzWith (∑ i, M i) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ _ := dist_le_sum_of_bounded_coordinate_derivs hd hb x y
    _ ≤ ∑ i, (M i : ℝ) * dist x y := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (M i).coe_nonneg
    _ = _ := by simp [Finset.sum_mul]

/-- **Bounded first partials imply joint continuity in the plane.**
Suppose both coordinate partial derivatives of a real-valued function on $\mathbb R^2$ exist
at every point, and both absolute values are bounded everywhere by the same real number $C$.
Then the function is continuous on the plane.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.5, p. 50. -/
theorem continuous_of_bounded_planar_partials {g : ℝ × ℝ → ℝ} {C : ℝ}
    (hx : ∀ y, Differentiable ℝ (fun x => g (x, y)))
    (hy : ∀ x, Differentiable ℝ (fun y => g (x, y)))
    (hbx : ∀ x y, |deriv (fun u => g (u, y)) x| ≤ C)
    (hby : ∀ x y, |deriv (fun v => g (x, v)) y| ≤ C) :
    Continuous g := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbx 0 0)
  have H : LipschitzWith ⟨2 * C, by positivity⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨x,y⟩ ⟨u,v⟩
    have hx' := step_bound C (hx y) (fun t => hbx t y) x u
    have hy' := step_bound C (hy u) (fun t => hby u t) y v
    calc
      _ ≤ _ := (dist_triangle _ (g (u, y)) _).trans (add_le_add hx' hy')
      _ ≤ 2 * C * dist (x, y) (u, v) := by
        rw [Prod.dist_eq]
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left (dist x u) (dist y v)) hC,
          mul_le_mul_of_nonneg_left (le_max_right (dist x u) (dist y v)) hC]
  exact H.continuous

end CoordinateLipschitz
