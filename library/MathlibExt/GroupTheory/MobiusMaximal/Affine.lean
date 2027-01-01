/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MobiusMaximal.Chart
import Mathlib.Tactic.FieldSimp

/-!
# Positive affine maps in Cayley coordinates

The affine map extends continuously across the cut because it has a fractional linear formula
with a denominator that never vanishes on the circle. A rotation of the output is absorbed in
the two coefficients by multiplying both by a square root of the rotation.
-/

open scoped ComplexConjugate
open Complex

noncomputable section

namespace MobiusMaximal

open scoped Classical in
private def extMap (a b : ℝ) (z : Circle) : Circle :=
  if z = 1 then 1 else point (a * coord z + b)

@[simp] private theorem extMap_one (a b : ℝ) : extMap a b 1 = 1 := by simp [extMap]

@[simp] private theorem extMap_point (a b x : ℝ) : extMap a b (point x) = point (a * x + b) := by
  simp [extMap, point_ne_one]

private theorem circle_cases (P : Circle → Prop) (hp : P 1) (hx : ∀ x, P (point x)) : ∀ z, P z := by
  intro z
  by_cases h : z = 1
  · rwa [h]
  · simpa only [point_coord h] using hx (coord z)

private theorem denominator {α β : ℂ} (hn : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) (z : Circle) :
    star β * z + star α ≠ (0 : ℂ) := by
  intro h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  simp only [norm_mul, norm_star, Circle.norm_coe, mul_one, norm_neg] at he
  rw [he] at hn
  norm_num at hn

private theorem formula {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ α β : ℂ, ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧
      ∀ z : Circle, (extMap a b z : ℂ) = (α * z + β) / (star β * z + star α) := by
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos_of_pos ha
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  let α : ℂ := ((a + 1) / (2 * s) : ℝ) + ((b / (2 * s) : ℝ) : ℂ) * I
  let β : ℂ := ((a - 1) / (2 * s) : ℝ) - ((b / (2 * s) : ℝ) : ℂ) * I
  have hn : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
    simp only [α, β, ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im,
      mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, zero_add, add_zero, sub_zero, zero_sub]
    field_simp
    nlinarith [show s ^ 2 = a from Real.sq_sqrt ha.le]
  refine ⟨α, β, hn, circle_cases _ ?_ ?_⟩
  · rw [extMap_one, eq_div_iff (denominator hn 1)]
    simp [α, β]
    ring
  · intro x
    rw [extMap_point, eq_div_iff (denominator hn _), coe_point, coe_point]
    have hx (u : ℝ) : (u : ℂ) + I ≠ 0 := by
      intro he
      simpa using congrArg im he
    have hx₁ := hx x
    have hx₂ := hx (a * x + b)
    simp only [ofReal_add, ofReal_mul] at hx₂
    simp only [α, β, star_def, map_add, map_sub, map_mul, conj_ofReal, conj_I]
    push_cast
    field_simp
    ring_nf
    simp [I_sq, I_pow_three]

private theorem extMap_continuous {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous (extMap a b) := by
  obtain ⟨α, β, hn, he⟩ := formula ha b
  apply continuous_induced_rng.mpr
  change Continuous fun z : Circle => (extMap a b z : ℂ)
  simp_rw [he]
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (denominator hn)

private theorem extMap_leftInv {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Function.LeftInverse (extMap a⁻¹ (-b / a)) (extMap a b) := by
  apply circle_cases
  · simp
  · intro x
    rw [extMap_point, extMap_point]
    congr 1
    field_simp
    ring

/-- The positive affine map `x ↦ a * x + b` in Cayley coordinates extends fixing `1`.
Every rotation of its output has the normalized circle Möbius formula. -/
public theorem exists_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ f : Circle ≃ₜ Circle, f 1 = 1 ∧ (∀ x, f (point x) = point (a * x + b)) ∧
      ∀ r : Circle, ∃ α β : ℂ, ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 ∧
        ∀ z : Circle, (↑(r * f z) : ℂ) = (α * z + β) / (star β * z + star α) := by
  have hr : Function.RightInverse (extMap a⁻¹ (-b / a)) (extMap a b) := by
    have hi := extMap_leftInv (inv_pos.mpr ha) (-b / a)
    rw [inv_inv, show -(-b / a) / a⁻¹ = b by field_simp] at hi
    exact hi
  let f : Circle ≃ₜ Circle :=
    ⟨⟨extMap a b, extMap a⁻¹ (-b / a), extMap_leftInv ha b, hr⟩,
      extMap_continuous ha b, extMap_continuous (inv_pos.mpr ha) (-b / a)⟩
  refine ⟨f, extMap_one a b, extMap_point a b, fun r => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective r
  let u := Circle.exp (t / 2)
  have hu : Circle.exp t = u * u := by rw [← Circle.exp_add, add_halves]
  obtain ⟨α, β, hn, he⟩ := formula ha b
  refine ⟨u * α, u * β, by simpa only [norm_mul, Circle.norm_coe, one_mul] using hn, ?_⟩
  intro z
  rw [hu, Circle.coe_mul, Circle.coe_mul]
  change (u : ℂ) * u * (extMap a b z : ℂ) = _
  rw [he, star_mul, star_mul, show star (u : ℂ) = (u : ℂ)⁻¹ by
    rw [star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]]
  have hd := denominator hn z
  have hne := Circle.coe_ne_zero u
  rw [show star β * (u : ℂ)⁻¹ * z + star α * (u : ℂ)⁻¹ =
    (star β * z + star α) / (u : ℂ) by ring]
  field_simp

end MobiusMaximal
