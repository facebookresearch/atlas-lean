/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Projection
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A length potential for a directed half-step

A tangent chord is a scalar multiple of the velocity of the inner ellipse.
The partial derivative with respect to the second angle fixes its orientation.
The derivative of the chord length is therefore a difference of caustic speeds,
with the chain rule applied at the moving endpoint.

Integrating the speed of the inner ellipse gives a potential on the real line.
Its increment over a full turn is independent of the starting anomaly.
-/

open Real

namespace MathlibExt.Dynamics.EllipticBilliard

variable {a b A B t u : ℝ} {F : ℝ → ℝ}

-- Resolve the chord in the tangent direction, without dividing by a trigonometric factor.
private lemma scaled_chord {p q : ℝ} (h : Link p q t u) :
    p * cos t - cos u = slope p q u t * (-sin u) ∧
    q * sin t - sin u = slope p q u t * cos u := by
  have he := h.2.2
  unfold pairing at he
  unfold slope
  constructor
  · linear_combination cos u * he - (p * cos t) * sin_sq_add_cos_sq u
  · linear_combination sin u * he - (q * sin t) * sin_sq_add_cos_sq u

/-- For nonzero inner semiaxes and a directed link, the displacement from the
contact to the table point is the partial derivative of the pairing in the contact angle
times the caustic velocity at that angle. -/
public lemma Link.chord_coordinates (h : Link (a / A) (b / B) t u)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    a * cos t - A * cos u = slope (a / A) (b / B) u t * (A * -sin u) ∧
    b * sin t - B * sin u = slope (a / A) (b / B) u t * (B * cos u) := by
  obtain ⟨hx, hy⟩ := scaled_chord h
  constructor
  · calc
      _ = A * ((a / A) * cos t - cos u) := by
        rw [mul_sub, ← mul_assoc A, mul_div_cancel₀ _ hA]
      _ = _ := by rw [hx, mul_left_comm]
  · calc
      _ = B * ((b / B) * sin t - sin u) := by
        rw [mul_sub, ← mul_assoc B, mul_div_cancel₀ _ hB]
      _ = _ := by rw [hy, mul_left_comm]

private lemma radial_deriv {x y : ℝ → ℝ} {dx dy r v : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hr : 0 < r)
    (hval : x t ^ 2 + y t ^ 2 = r ^ 2) (hdot : x t * dx + y t * dy = r * v) :
    HasDerivAt (fun s => Real.sqrt (x s ^ 2 + y s ^ 2)) v t := by
  have hsq : HasDerivAt (fun s => x s ^ 2 + y s ^ 2)
      (2 * x t * dx + 2 * y t * dy) t := by
    simpa using! (hx.pow 2).add (hy.pow 2)
  have hne : x t ^ 2 + y t ^ 2 ≠ 0 := by
    rw [hval]
    exact pow_ne_zero _ hr.ne'
  have hv : v = (2 * x t * dx + 2 * y t * dy) / (2 * Real.sqrt (x t ^ 2 + y t ^ 2)) := by
    rw [hval, Real.sqrt_sq hr.le, eq_div_iff (mul_ne_zero two_ne_zero hr.ne')]
    linear_combination -2 * hdot
  rw [hv]
  exact hsq.sqrt hne

/-- For strictly nested confocal ellipses with positive semiaxes, let a contact
angle function F have derivative v at t and give a directed link there. The derivative of
the segment length at t is v times the caustic speed at F(t) minus that at t. -/
public lemma hasDerivAt_spanLength (hA : 0 < A) (ha : A < a) (hB : 0 < B) (hb : B < b)
    (hc : a ^ 2 - A ^ 2 = b ^ 2 - B ^ 2)
    {v : ℝ} (hF : HasDerivAt F v t) (h : Link (a / A) (b / B) t (F t)) :
    HasDerivAt (fun s => spanLength a b A B s (F s))
      (causticSpeed A B (F t) * v - causticSpeed A B t) t := by
  let x := fun s => a * cos s - A * cos (F s)
  let y := fun s => b * sin s - B * sin (F s)
  have hx : HasDerivAt x (a * -sin t - A * (-sin (F t) * v)) t :=
    ((Real.hasDerivAt_cos t).const_mul a).sub (hF.cos.const_mul A)
  have hy : HasDerivAt y (b * cos t - B * (cos (F t) * v)) t :=
    ((Real.hasDerivAt_sin t).const_mul b).sub (hF.sin.const_mul B)
  let z := slope (a / A) (b / B) (F t) t
  have hz : z < 0 := h.slope_neg ((one_lt_div hA).2 ha) ((one_lt_div hB).2 hb)
  have hr := mul_pos (neg_pos.mpr hz) (causticSpeed_pos hA hB (F t))
  obtain ⟨h₁, h₂⟩ := h.chord_coordinates hA.ne' hB.ne'
  have hs := causticSpeed_sq A B (F t)
  refine radial_deriv (x := x) (y := y) hx hy hr ?_ ?_
  · dsimp only [x, y, z]
    rw [h₁, h₂]
    linear_combination -(slope (a / A) (b / B) (F t) t ^ 2) * hs
  · dsimp only [x, y, z]
    rw [h₁, h₂]
    have hp := h.velocity_projection hA ha hB hb hc
    linear_combination slope (a / A) (b / B) (F t) t * hp +
      (slope (a / A) (b / B) (F t) t * v) * hs

private lemma value_at_zero {f : ℝ → ℝ} (h : ∀ s, HasDerivAt f 0 s) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- For strictly nested confocal ellipses with positive semiaxes and a
differentiable map giving a directed link everywhere, the half-step length is a constant
plus the change of a potential. The potential gains a fixed amount over a full turn. -/
public lemma exists_length_potential (hA : 0 < A) (ha : A < a) (hB : 0 < B) (hb : B < b)
    (hc : a ^ 2 - A ^ 2 = b ^ 2 - B ^ 2) (hF : Differentiable ℝ F)
    (hlink : ∀ t, Link (a / A) (b / B) t (F t)) :
    ∃ (C : ℝ) (V : ℝ → ℝ), (∀ t, spanLength a b A B t (F t) = C + V (F t) - V t) ∧
      ∃ D : ℝ, ∀ t, V (t + 2 * π) = V t + D := by
  let V := fun t => ∫ s in (0 : ℝ)..t, causticSpeed A B s
  have hg : Continuous (causticSpeed A B) := by
    unfold causticSpeed
    have hsin : Continuous (fun s => A ^ 2 * sin s ^ 2) :=
      continuous_const.mul (Real.continuous_sin.pow 2)
    have hcos : Continuous (fun s => B ^ 2 * cos s ^ 2) :=
      continuous_const.mul (Real.continuous_cos.pow 2)
    exact (hsin.add hcos).sqrt
  have hV (s : ℝ) : HasDerivAt V (causticSpeed A B s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  let E := fun t => spanLength a b A B t (F t) - (V (F t) - V t)
  have hE (s : ℝ) : HasDerivAt E 0 s := by
    have hs := (hF s).hasDerivAt
    have hlen := hasDerivAt_spanLength hA ha hB hb hc hs (hlink s)
    have hcomp := (hV (F s)).comp s hs
    have he := hlen.sub (hcomp.sub (hV s))
    rw [sub_self] at he
    exact he
  let W := fun t => V (t + 2 * π) - V t
  have hW (s : ℝ) : HasDerivAt W 0 s := by
    have hshift := (hV (s + 2 * π)).comp s ((hasDerivAt_id' s).add_const (2 * π))
    have hper : causticSpeed A B (s + 2 * π) = causticSpeed A B s := by
      simp only [causticSpeed, sin_add_two_pi, cos_add_two_pi]
    have hw := hshift.sub (hV s)
    rw [hper, mul_one, sub_self] at hw
    exact hw
  refine ⟨E 0, V, ?_, W 0, ?_⟩
  · intro s
    rw [← value_at_zero hE s]
    unfold E
    ring
  · intro s
    exact sub_eq_iff_eq_add'.mp (value_at_zero hW s)

end MathlibExt.Dynamics.EllipticBilliard
