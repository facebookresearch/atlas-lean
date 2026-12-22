/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Optimization.RandomHyperplane
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson

open Finset
open scoped BigOperators

open Real Set MeasureTheory ProbabilityTheory

private lemma tangent {t u : ℝ} (ht : π / 2 ≤ t) (ht' : t ≤ π) (hu : u ∈ Icc 0 π)
    (endpt : t * sin t ≤ 1 - cos t) : cos t-cos u ≤ (u-t)*sin t := by
  let F x := (x-t)*sin t+cos x-cos t
  have D x : HasDerivAt F (sin t-sin x) x := by
    simpa [F,sub_eq_add_neg] using ((((hasDerivAt_id x).sub_const t).mul_const (sin t)).add
      (hasDerivAt_cos x)).sub_const (cos t)
  have inc {a b : ℝ} (hab : a≤b) (h : ∀ x ∈ Icc a b, sin x≤sin t) : F a≤F b := by
    apply (monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x _ => (D x).continuousAt.continuousWithinAt)
      (fun x _ => (D x).differentiableAt.differentiableWithinAt) (fun x hx => ?_))
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    rw [(D x).deriv]; exact sub_nonneg.mpr (h x (interior_subset hx))
  have sinDown {a b : ℝ} (ha : π/2 ≤ a) (hb : b ≤ π) (ab : a≤b) : sin b ≤ sin a := by
    rw [← sin_pi_sub a, ← sin_pi_sub b]
    apply monotoneOn_sin <;> first | constructor <;> linarith [pi_pos] | linarith
  have h : 0 ≤ F u := by
    by_cases lo : u ≤ π-t
    · have H := inc hu.1 (fun x hx => by rw [← sin_pi_sub t]; apply monotoneOn_sin <;> first
      | constructor <;> linarith [hx.1,hx.2,pi_pos] | linarith [hx.2])
      have z : 0 ≤ F 0 := by dsimp [F]; rw [cos_zero]; linarith
      exact z.trans H
    · by_cases mid : u≤t
      · have H : AntitoneOn F (Icc u t) := antitoneOn_of_deriv_nonpos (convex_Icc u t)
          (fun x _ => (D x).continuousAt.continuousWithinAt)
          (fun x _ => (D x).differentiableAt.differentiableWithinAt) (fun x hx => by
            have m : x ∈ Icc u t := interior_subset hx
            rw [(D x).deriv]; apply sub_nonpos.mpr; by_cases l : x≤π/2
            · rw [← sin_pi_sub t]; apply monotoneOn_sin <;> first
              | constructor <;> linarith [m.1,m.2,hu.1,pi_pos] | linarith [m.1]
            · exact sinDown (by linarith) ht' m.2)
        simpa [F] using H (left_mem_Icc.mpr mid) (right_mem_Icc.mpr mid) mid
      · have H := inc (le_of_not_ge mid) (fun x hx => sinDown ht (hx.2.trans hu.2) hx.1)
        simpa [F] using H
  dsimp only [F] at h; linarith

/-- **A high relaxation value guarantees a high expected cut after hyperplane rounding.**
Let nonnegative weights on unordered pairs of a finite linearly ordered vertex set sum to
one. Assign a unit vector in a real Euclidean space to each vertex. Fix an angle
$\pi/2\le t\le\pi$ with $t\sin t\le1-\cos t$. If the weighted mean of half of one minus
the endpoint inner product is at least $(1-\cos t)/2$, a cut by the signs of projections
onto a standard Gaussian direction has expected weight at least $t/\pi$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 11.72, p. 366, gives the expected-cut guarantee in terms of the
graph SDP optimum for its stated angle range; (11.34)–(11.36), p. 365, analyze hyperplane
rounding. The weighted statement for a supplied feasible assignment under the displayed angle
inequality is proved here. -/
theorem high_value_hyperplane_rounding {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (w : V → V → ℝ) (pos : ∀ i j, 0 ≤ w i j) (mass : ∑ e ∈ pairs V, w e.1 e.2 = 1)
    (v : V → EuclideanSpace ℝ (Fin m)) (unit : ∀ i, ‖v i‖ = 1) (t : ℝ) (lo : π / 2 ≤ t)
    (hi : t ≤ π) (cond : t * sin t ≤ 1 - cos t) (val : (1 - cos t) / 2 ≤ vectorObjective w v) :
    t/π ≤ ∫ r, cutWeight w (univ.filter fun i => 0 ≤ inner ℝ (v i) r)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  classical
  rw [integral_cutWeight_hyperplane w unit]; let θ (e : V × V) := arccos (inner ℝ (v e.1) (v e.2))
  let W (e : V × V) := w e.1 e.2
  have angle e : cos (θ e) = inner ℝ (v e.1) (v e.2) := by
    have H := abs_le.mp (abs_inner_le_one (unit e.1) (unit e.2)); exact cos_arccos H.1 H.2
  have obj : vectorObjective w v = (1-(∑ e ∈ pairs V,W e*cos (θ e)))/2 := by
    unfold vectorObjective; simp only [angle,W,mul_sub,mul_one, ← sum_div,sum_sub_distrib,mass]
  rw [obj] at val
  have mean : t ≤ ∑ e ∈ pairs V,W e*θ e := by
    rcases hi.eq_or_lt with eq|lt
    · subst t; rw [cos_pi] at val
      have non e : 0 ≤ W e*(1+cos (θ e)) := mul_nonneg (pos ..) (by linarith [neg_one_le_cos (θ e)])
      have sum0 : (∑ e ∈ pairs V,W e*(1+cos (θ e)))=0 := by
        apply le_antisymm _ (sum_nonneg fun e _ => non e)
        simp only [mul_add,mul_one,sum_add_distrib]
        change (∑ e ∈ pairs V,w e.1 e.2)+_≤_; rw [mass]; linarith
      have H e (he : e ∈ pairs V) : W e*θ e=W e*π := by
        have z := (sum_eq_zero_iff_of_nonneg (fun e _ => non e)).mp sum0 e he
        rcases mul_eq_zero.mp z with z|z
        · simp [z]
        · have c : inner ℝ (v e.1) (v e.2) = -1 := by rw [← angle]; linarith
          simp [θ,c]
      rw [sum_congr rfl H, ← sum_mul]; change _ ≤ (∑ e ∈ pairs V,w e.1 e.2)*_; rw [mass,one_mul]
    · have h := sum_le_sum (s := pairs V) (fun e _ => mul_le_mul_of_nonneg_left
        (tangent lo hi ⟨arccos_nonneg _,arccos_le_pi _⟩ cond (u := θ e)) (pos e.1 e.2))
      change (∑ e ∈ pairs V,W e*(cos t-cos (θ e))) ≤ ∑ e ∈ pairs V,W e*((θ e-t)*sin t) at h
      simp only [← mul_assoc,mul_sub,sum_sub_distrib, ← sum_mul] at h
      have w1 : ∑ e ∈ pairs V,W e=1 := mass
      rw [w1,one_mul,one_mul] at h
      have sp := sin_pos_of_pos_of_lt_pi (show 0<t by linarith [pi_pos]) lt
      by_contra! bad; nlinarith only [h,val,mul_pos (sub_pos.mpr bad) sp]
  unfold hyperplaneExpectation; simp only [← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right mean pi_pos.le

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson
