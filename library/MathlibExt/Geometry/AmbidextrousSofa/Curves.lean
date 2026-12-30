/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofa.Parameter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Three arcs of the symmetric sofa

The outside contact point `(X,Y)` determines both the support `H` and the inner contact
point `(U,V)`. A third arc `(P,Q)` traces the inner corner until the halfway angle. The
velocities below are only needed off the two transition angles.
-/

open Real Set Filter Topology

noncomputable section

namespace MovingSofa.Romik.Parameters

variable (p : Parameters)

@[expose] public section

/-- Angle at which the outer boundary becomes circular. -/
def b : ℝ := π / 2 - p.β

/-- Support on the middle interval. -/
def M (t : ℝ) := p.C * cos (t / 2 + π / 8)

/-- Support at the complementary angle on the middle interval. -/
def N (t : ℝ) := p.C * sin (t / 2 + π / 8)

/-- Horizontal coordinate of the outer contact point. -/
def X (t : ℝ) :=
  if t ≤ p.β then p.a else if t ≤ p.b then p.M t * cos t + p.N t * sin t / 2
    else (p.a + cos t) / 2

/-- Vertical coordinate of the outer contact point. -/
def Y (t : ℝ) :=
  if t ≤ p.β then 0 else if t ≤ p.b then p.M t * sin t - p.N t * cos t / 2
    else sin t / 2

/-- Projection of the outer contact point onto the rotating normal. -/
def H (t : ℝ) := cos t * p.X t + sin t * p.Y t

/-- Horizontal coordinate of the inner contact point. -/
def U (t : ℝ) := p.X t - cos t

/-- Vertical coordinate of the inner contact point. -/
def V (t : ℝ) := sin t - p.Y t

/-- Horizontal coordinate of the corner on the central arc. -/
def P (t : ℝ) := sin t * (1 - p.N t) - cos t * (1 - p.M t)

/-- Vertical coordinate of the corner on the central arc. -/
def Q (t : ℝ) := sin t * (1 - p.M t) + cos t * (1 - p.N t)

/-- The four contact coordinate derivatives for outer radius of curvature `k`. -/
def Tangents (t k : ℝ) : Prop :=
  HasDerivAt p.X (-k * sin t) t ∧ HasDerivAt p.Y (k * cos t) t ∧
  HasDerivAt p.U ((1 - k) * sin t) t ∧ HasDerivAt p.V ((1 - k) * cos t) t

end

private lemma first_join :
    p.M p.β * cos p.β + p.N p.β * sin p.β / 2 = p.a ∧
    p.M p.β * sin p.β - p.N p.β * cos p.β / 2 = 0 := by
  unfold M N
  rw [p.match_cos, p.match_sin]
  constructor
  · linear_combination p.a * sin_sq_add_cos_sq p.β - sin p.β * p.width
  · linear_combination cos p.β * p.width

/-- Complementary angles interchange the middle support functions. -/
public lemma reflect (t : ℝ) :
    p.M (π / 2 - t) = p.N t ∧ p.N (π / 2 - t) = p.M t := by
  unfold M N
  rw [show (π / 2 - t) / 2 + π / 8 = π / 2 - (t / 2 + π / 8) by ring,
    cos_pi_div_two_sub, sin_pi_div_two_sub]
  exact ⟨rfl, rfl⟩

private lemma last_join :
    p.M p.b * cos p.b + p.N p.b * sin p.b / 2 = (p.a + cos p.b) / 2 ∧
    p.M p.b * sin p.b - p.N p.b * cos p.b / 2 = sin p.b / 2 := by
  unfold b
  rw [(p.reflect _).1, (p.reflect _).2, cos_pi_div_two_sub, sin_pi_div_two_sub]
  unfold M N
  rw [p.match_cos, p.match_sin]
  constructor
  · linear_combination p.a / 2 * sin_sq_add_cos_sq p.β - sin p.β / 2 * p.width
  · linear_combination -cos p.β / 2 * p.width

/-- Both seams of the outer contact arc are continuous. -/
public lemma continuous_outer : Continuous p.X ∧ Continuous p.Y := by
  have h : p.β ≤ p.b := by unfold b; linarith [p.β_lt]
  constructor
  · unfold X
    refine Continuous.if_le continuous_const (Continuous.if_le ?_ ?_ continuous_id
      continuous_const (fun _ e ↦ e.symm ▸ p.last_join.1)) continuous_id continuous_const ?_
    · unfold M N; fun_prop
    · fun_prop
    · intro t ht
      change t = p.β at ht
      rw [ht, ite_eq_left h, p.first_join.1]
  · unfold Y
    refine Continuous.if_le continuous_const (Continuous.if_le ?_ ?_ continuous_id
      continuous_const (fun _ e ↦ e.symm ▸ p.last_join.2)) continuous_id continuous_const ?_
    · unfold M N; fun_prop
    · fun_prop
    · intro t ht
      change t = p.β at ht
      rw [ht, ite_eq_left h, p.first_join.2]

/-- The two contact points agree at the top of the profile. -/
public lemma top : p.X (π / 2) = p.a / 2 ∧ p.Y (π / 2) = 1 / 2 ∧
    p.U (π / 2) = p.a / 2 ∧ p.V (π / 2) = 1 / 2 := by
  have h : ¬π / 2 ≤ p.β := by linarith [p.β_lt, pi_pos]
  have k : ¬π / 2 ≤ p.b := by unfold b; linarith [p.β_pos]
  norm_num [U, V, X, Y, h, k]

/-- The inner arc meets the central arc at the first transition. -/
public lemma join : p.X p.β = p.a ∧ p.Y p.β = 0 ∧ p.P p.β = p.U p.β ∧ p.Q p.β = p.V p.β := by
  simp only [P, Q, U, V, X, Y, le_refl, ite_true, true_and]
  have hn : p.N p.β = 2 / 3 := p.match_sin
  constructor
  · linear_combination p.first_join.1 - 3 * sin p.β / 2 * hn
  · linear_combination -p.first_join.2 - 3 * cos p.β / 2 * hn

/-- The central arc ends on the vertical axis, at nonnegative height. -/
public lemma center : p.P (π / 4) = 0 ∧ 0 ≤ p.Q (π / 4) := by
  have h : 0 ≤ 1 - p.C * (√2 / 2) := by
    have r : √2 < 3 / 2 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [mul_lt_mul_of_pos_right p.C_lt (show 0 < √2 by positivity)]
  unfold P Q M N
  rw [show π / 4 / 2 + π / 8 = π / 4 by ring, sin_pi_div_four, cos_pi_div_four]
  exact ⟨sub_self _, add_nonneg (mul_nonneg (by positivity) h) (mul_nonneg (by positivity) h)⟩

/-- On the middle arc the support equals `M`. -/
public lemma H_middle {t : ℝ} (ht : t ∈ Icc p.β p.b) : p.H t = p.M t := by
  have hx : p.X t = p.M t * cos t + p.N t * sin t / 2 := by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, p.join.1, p.first_join.1]
    · simp [X, not_le.mpr e, ht.2]
  have hy : p.Y t = p.M t * sin t - p.N t * cos t / 2 := by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, p.join.2.1, p.first_join.2]
    · simp [Y, not_le.mpr e, ht.2]
  rw [H, hx, hy]
  linear_combination p.M t * sin_sq_add_cos_sq t

/-- The middle support is strictly decreasing and its endpoint value is two thirds. -/
public lemma M_bounds : StrictAntiOn p.M (Icc p.β p.b) ∧ p.M p.b = 2 / 3 := by
  refine ⟨?_, (p.reflect p.β).1.trans p.match_sin⟩
  intro t ht u hu h
  have mem (x : ℝ) (hx : x ∈ Icc p.β p.b) : x / 2 + π / 8 ∈ Icc 0 π := by
    simp only [mem_Icc, b] at hx
    constructor <;> linarith [p.β_pos, pi_pos]
  exact mul_lt_mul_of_pos_left (strictAntiOn_cos (mem t ht) (mem u hu) (by linarith)) p.C_pos

/-- Derivatives of the two middle support functions. -/
public lemma middle_deriv (t : ℝ) :
    HasDerivAt p.M (-p.N t / 2) t ∧ HasDerivAt p.N (p.M t / 2) t := by
  have h := ((hasDerivAt_id' t).div_const 2).add_const (π / 8)
  constructor
  · convert h.cos.const_mul p.C using 1
    · rfl
    unfold N; ring
  · convert h.sin.const_mul p.C using 1
    · rfl
    unfold M; ring

/-- Derivatives of the central arc. -/
public lemma corner_deriv (t : ℝ) :
    HasDerivAt p.P ((1 - 3 * p.N t / 2) * cos t + (1 - 3 * p.M t / 2) * sin t) t ∧
    HasDerivAt p.Q ((1 - 3 * p.M t / 2) * cos t - (1 - 3 * p.N t / 2) * sin t) t := by
  obtain ⟨hm, hn⟩ := p.middle_deriv t
  constructor
  · convert ((hasDerivAt_sin t).mul (hn.const_sub 1)).sub
      ((hasDerivAt_cos t).mul (hm.const_sub 1)) using 1 <;> first | rfl | ring
  · convert ((hasDerivAt_sin t).mul (hm.const_sub 1)).add
      ((hasDerivAt_cos t).mul (hn.const_sub 1)) using 1 <;> first | rfl | ring

private lemma tangent {t k : ℝ} (hx : HasDerivAt p.X (-k * sin t) t)
    (hy : HasDerivAt p.Y (k * cos t) t) : p.Tangents t k := by
  refine ⟨hx, hy, ?_, ?_⟩
  · convert hx.sub (hasDerivAt_cos t) using 1 <;> first | rfl | ring
  · convert (hasDerivAt_sin t).sub hy using 1 <;> first | rfl | ring

/-- Contact velocities before the first transition. -/
public lemma tangent_left {t : ℝ} (ht : t < p.β) : p.Tangents t 0 := by
  apply p.tangent
  · simp only [neg_zero, zero_mul]
    apply (hasDerivAt_const t p.a).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with u hu using ite_eq_left hu.le
  · rw [zero_mul]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with u hu using ite_eq_left hu.le

/-- Contact velocities strictly between the transitions. -/
public lemma tangent_middle {t : ℝ} (ht : t ∈ Ioo p.β p.b) : p.Tangents t (3 * p.M t / 4) := by
  obtain ⟨hm, hn⟩ := p.middle_deriv t
  apply p.tangent
  · have h := (hm.mul (hasDerivAt_cos t)).add ((hn.mul (hasDerivAt_sin t)).div_const 2)
    convert h.congr_of_eventuallyEq (f₁ := p.X) ?_ using 1
    · ring
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      simp [X, not_le.mpr hu.1, hu.2.le]
  · have h := (hm.mul (hasDerivAt_sin t)).sub ((hn.mul (hasDerivAt_cos t)).div_const 2)
    convert h.congr_of_eventuallyEq (f₁ := p.Y) ?_ using 1
    · ring
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      simp [Y, not_le.mpr hu.1, hu.2.le]

/-- Contact velocities after the second transition. -/
public lemma tangent_right {t : ℝ} (ht : p.b < t) : p.Tangents t (1 / 2) := by
  have hb : p.β < p.b := by unfold b; linarith [p.β_lt]
  apply p.tangent
  · have h := ((hasDerivAt_cos t).const_add p.a).div_const 2
    convert h.congr_of_eventuallyEq (f₁ := p.X) ?_ using 1
    · ring
    · filter_upwards [lt_mem_nhds ht] with u hu
      simp [X, not_le.mpr (hb.trans hu), not_le.mpr hu]
  · have h := (hasDerivAt_sin t).div_const 2
    convert h.congr_of_eventuallyEq (f₁ := p.Y) ?_ using 1
    · ring
    · filter_upwards [lt_mem_nhds ht] with u hu
      simp [Y, not_le.mpr (hb.trans hu), not_le.mpr hu]

/-- Away from the seams, both contact speeds are positive after the first transition. -/
public lemma speeds {t : ℝ} (ht : p.β < t) (hb : t ≠ p.b) :
    ∃ k ∈ Ioo (0 : ℝ) 1, p.Tangents t k := by
  rcases hb.lt_or_gt with h | h
  · have hβ := ht.le.trans h.le
    have lo := p.M_bounds.1 ⟨ht.le, h.le⟩ (right_mem_Icc.mpr hβ) h
    rw [p.M_bounds.2] at lo
    have hi := mul_le_mul_of_nonneg_left (cos_le_one (t / 2 + π / 8)) p.C_pos.le
    change p.M t ≤ _ at hi
    exact ⟨_, ⟨by linarith, by linarith [p.C_lt]⟩, p.tangent_middle ⟨ht, h⟩⟩
  · exact ⟨_, by constructor <;> norm_num, p.tangent_right h⟩

end MovingSofa.Romik.Parameters
