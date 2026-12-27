/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EllipticBilliardOddSegmentSums
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum
import MathlibExt.Dynamics.EllipticBilliard.Step
import MathlibExt.Dynamics.EllipticBilliard.Length
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the directed half-step and odd segment sums

Either axis ratio reaching one can prevent a forward step. For two concentric
circles with radii two and one, each directed step has constant length.
A triangle in a noncircular ellipse fixes the two sums and the perimeter
for every orbit with the same period and caustic.
-/

open Real MathlibExt.Dynamics.EllipticBilliard

-- Dropping either strict inequality can destroy existence at an axis.
example (q : ℝ) : ¬ ∃ u, Link 1 q 0 u := by
  rintro ⟨u, hu⟩
  have hs := sin_pos_of_pos_of_lt_pi hu.1 (by simpa using hu.2.1)
  have hc : cos u = 1 := by simpa [pairing] using hu.2.2
  have he := sin_sq_add_cos_sq u
  rw [hc] at he
  nlinarith

example (p : ℝ) : ¬ ∃ u, Link p 1 (π / 2) u := by
  rintro ⟨u, hu⟩
  have hs : 0 < sin (u - π / 2) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.1) (by linarith only [hu.2.1])
  rw [sin_sub, cos_pi_div_two, sin_pi_div_two] at hs
  have hc : sin u = 1 := by simpa [pairing] using hu.2.2
  have he := sin_sq_add_cos_sq u
  rw [hc] at he
  nlinarith

-- A concentric circle of radius one in a table of radius two.
private lemma circle_link (t : ℝ) : Link (2 / 1) (2 / 1) t (t + π / 3) := by
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  unfold pairing
  rw [div_one, cos_add, sin_add, cos_pi_div_three]
  linear_combination sin_sq_add_cos_sq t

-- The forward solution is unique, including when the two axis ratios coincide.
example (t u : ℝ) : Link (2 / 1) (2 / 1) t u ↔ u = t + π / 3 := by
  have h : (1 : ℝ) < 2 / 1 := by simp
  obtain ⟨F, _, _, _, hF⟩ := exists_step h h
  rw [hF t u, ← (hF t _).mp (circle_link t)]

-- The contact parameter advances by a fixed angle, and the length derivative vanishes.
example (t : ℝ) : HasDerivAt (fun s => spanLength 2 2 1 1 s (s + π / 3)) 0 t := by
  have hspeed (s : ℝ) : causticSpeed 1 1 s = 1 := by
    simp [causticSpeed, sin_sq_add_cos_sq]
  have hd := hasDerivAt_spanLength (a := 2) (b := 2) (A := 1) (B := 1)
    zero_lt_one one_lt_two zero_lt_one one_lt_two rfl
    ((hasDerivAt_id' t).add_const (π / 3)) (circle_link t)
  simpa [hspeed] using hd

open MathlibExt.Dynamics.EllipticBilliardPonceletShared
open MathlibExt.Dynamics.EllipticBilliardOddSegmentSumsAMR50Problem0009Wanted

namespace MathlibExtTest.Dynamics.EllipticBilliard

noncomputable section

-- The table has squared semiaxes 525 and 400. Subtracting 336 gives 189 and 64.
private def angle : ℕ → ℝ
  | 0 => π / 2
  | 1 => arcsin (2 / 5) + π
  | 2 => 2 * π - arcsin (2 / 5)
  | i + 3 => angle i + 2 * π

private lemma angle_step : ∀ i, angle i < angle (i + 1)
  | 0 => by
    rw [angle, angle]
    linarith only [pi_pos, arcsin_pos.mpr (by norm_num : (0 : ℝ) < 2 / 5)]
  | 1 => by
    rw [angle, angle]
    linarith only [arcsin_lt_pi_div_two.mpr (by norm_num : (2 : ℝ) / 5 < 1)]
  | 2 => by
    rw [angle, angle, angle]
    linarith only [pi_pos, arcsin_pos.mpr (by norm_num : (0 : ℝ) < 2 / 5)]
  | i + 3 => by
    rw [angle, Nat.add_right_comm i 3 1, angle]
    exact add_lt_add_left (angle_step i) _

private def point (i : ℕ) := ellipsePoint (√525) 20 (angle i)

private lemma point_period (i : ℕ) : point (i + 3) = point i := by
  unfold point ellipsePoint
  rw [angle, cos_add_two_pi, sin_add_two_pi]

private lemma vertices : point 0 = (0, 20) ∧ point 1 = (-21, -8) ∧ point 2 = (21, -8) := by
  have hs : sin (arcsin (2 / 5)) = 2 / 5 := sin_arcsin (by norm_num) (by norm_num)
  have hc : √525 * cos (arcsin (2 / 5)) = 21 := by
    rw [cos_arcsin, ← Real.sqrt_mul (by norm_num),
      Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  unfold point ellipsePoint
  rw [angle, angle, angle, cos_add_pi, sin_add_pi, cos_two_pi_sub, sin_two_pi_sub,
    mul_neg, hc, hs]
  norm_num

private def foot : ℕ → ℝ × ℝ
  | 0 => (-63 / 5, 16 / 5)
  | 1 => (0, -8)
  | 2 => (63 / 5, 16 / 5)
  | i + 3 => foot i

-- Verify the three contacts at fractions 3/5, 1/2 and 2/5 of the directed sides.
private lemma contacts : ∀ i,
    OnCaustic (√525) 20 336 (foot i) ∧
    foot i ∈ openSegment ℝ (point i) (point (i + 1)) ∧
    (foot i).1 / ((√525) ^ 2 - 336) * ((point (i + 1)).1 - (point i).1) +
      (foot i).2 / (20 ^ 2 - 336) * ((point (i + 1)).2 - (point i).2) = 0
  | 0 => by
    rw [foot, vertices.1, vertices.2.1]
    refine ⟨?_, ⟨2 / 5, 3 / 5, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [OnCaustic, Prod.ext_iff]
  | 1 => by
    rw [foot, vertices.2.1, vertices.2.2]
    refine ⟨?_, ⟨1 / 2, 1 / 2, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [OnCaustic, Prod.ext_iff]
  | 2 => by
    rw [foot, vertices.2.2, show point (2 + 1) = point 0 from point_period 0, vertices.1]
    refine ⟨?_, ⟨3 / 5, 2 / 5, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [OnCaustic, Prod.ext_iff]
  | i + 3 => by
    rw [foot, point_period, Nat.add_right_comm i 3 1, point_period]
    exact contacts i

private def triangle : PonceletOrbit (√525) 20 336 3 where
  anomaly := angle
  anomaly_strictMono := strictMono_nat_of_lt_succ angle_step
  anomaly_add_period i := by rw [angle]
  contact := foot
  contact_onCaustic i := (contacts i).1
  contact_mem_side i := (contacts i).2.1
  side_tangent i := (contacts i).2.2

-- The triangle has sides 35, 42 and 35. Both sums and the perimeter then follow
-- for every orbit of this family by the two clauses of the public theorem.
example : triangle.perimeter = 112 ∧
    ∀ O : PonceletOrbit (√525) 20 336 3,
      ∑ i ∈ Finset.range 3, O.l i = 56 ∧
      ∑ i ∈ Finset.range 3, O.r i = 56 ∧ O.perimeter = 112 := by
  have hp : triangle.perimeter = 112 := by
    change (∑ i ∈ Finset.range 3, euclidDist (point i) (point (i + 1))) = 112
    have h3 : point 3 = (0, 20) := (point_period 0).trans vertices.1
    have h35 : √1225 = 35 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    have h42 : √1764 = 42 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    norm_num [Finset.sum_range_succ, vertices.1, vertices.2.1, vertices.2.2, h3,
      euclidDist, h35, h42]
  refine ⟨hp, fun O => ?_⟩
  have ha : 20 < √525 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨half, same⟩ := oddSegmentSumsInvariant_holds (√525) 20 336 3
    (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) ⟨1, rfl⟩
  obtain ⟨hl, hr⟩ := same O triangle
  rw [(half triangle).1, hp] at hl
  rw [(half triangle).2, hp] at hr
  exact ⟨by linarith only [hl], by linarith only [hr], by linarith only [hl, (half O).1]⟩

end

end MathlibExtTest.Dynamics.EllipticBilliard
