/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Arithmetic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry at a junction

If two nonzero incident edges cannot be shortened by adding a junction, their
unit directions have inner product at most -1/2. Three unit directions satisfying
this bound pairwise sum to zero. In the plane a given incoming direction then
fixes the two exits up to exchange.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

/-- Unit direction from p to q, taken to be zero at coincidence. -/
noncomputable def bearing (p q : Plane) := NormedSpace.normalize (q - p)

/-- The bearing between distinct points has norm one by `NormedSpace.norm_normalize`. -/
theorem bearing_unit {p q : Plane} (h : p ≠ q) : ‖bearing p q‖ = 1 :=
  NormedSpace.norm_normalize (sub_ne_zero.mpr h.symm)

/-- Reversing the endpoints negates the bearing by `NormedSpace.normalize_neg`. -/
theorem bearing_rev (p q : Plane) : bearing q p = -bearing p q := by
  rw [bearing, bearing, ← NormedSpace.normalize_neg, neg_sub]

/-- Scaling the bearing by the length recovers the displacement by
`NormedSpace.norm_smul_normalize`, including at coincidence. -/
theorem bearing_scale (p q : Plane) : ‖p - q‖ • bearing p q = q - p := by
  rw [norm_sub_rev, bearing, NormedSpace.norm_smul_normalize]

private theorem tangent_bound (u d : Plane) {a : ℝ} (ha : 0 < a) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖a • u - t • d‖ ≤ a - t * inner ℝ u d + t ^ 2 * ‖d‖ ^ 2 / (2 * a) := by
  have hs := norm_sub_sq_real (a • u) (t • d)
  rw [norm_smul, Real.norm_of_nonneg ha.le, hu, mul_one, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right] at hs
  rw [add_comm (a - _), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖a • u - t • d‖ - a)]

private theorem shorten_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : Plane)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 < ‖u + v‖) :
    ∃ z : Plane, ‖z‖ + ‖a • u - z‖ + ‖b • v - z‖ < a + b := by
  let d := u + v
  have hd : 1 < ‖d‖ := h
  have hd' : 0 < ‖d‖ := by linarith
  let m := ‖d‖ ^ 2 / (2 * a) + ‖d‖ ^ 2 / (2 * b)
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < ‖d‖ ^ 2 - ‖d‖ := by nlinarith
  obtain ⟨t, ht, hupp⟩ := exists_between (div_pos hn hm)
  have hs := mul_lt_mul_of_pos_left ((lt_div_iff₀ hm).mp hupp) ht
  have he : inner ℝ u d + inner ℝ v d = ‖d‖ ^ 2 := by
    rw [← inner_add_left]
    exact real_inner_self_eq_norm_sq _
  refine ⟨t • d, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  have h₁ := tangent_bound u d ha hu t
  have h₂ := tangent_bound v d hb hv t
  unfold m at hs
  simp only [div_eq_mul_inv] at h₁ h₂ hs
  linarith [congrArg (fun s : ℝ => t * s) he]

/-- At a pair of nonzero edges which cannot be shortened by inserting a junction,
the unit directions have inner product at most -1/2. -/
theorem no_shortening {p q r : Plane} (hq : p ≠ q) (hr : p ≠ r)
    (h : ∀ z : Plane, ‖p - q‖ + ‖p - r‖ ≤ ‖p - z‖ + ‖z - q‖ + ‖z - r‖) :
    inner ℝ (bearing p q) (bearing p r) ≤ -(1 / 2 : ℝ) := by
  by_contra! hh
  have hs : 1 < ‖bearing p q + bearing p r‖ := by
    nlinarith [norm_add_sq_real (bearing p q) (bearing p r), bearing_unit hq, bearing_unit hr,
      norm_nonneg (bearing p q + bearing p r)]
  obtain ⟨z, hz⟩ := shorten_pair (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hr)) _ _ (bearing_unit hq) (bearing_unit hr) hs
  rw [bearing_scale, bearing_scale, sub_sub, sub_sub] at hz
  have hc := h (p + z)
  rw [norm_sub_rev p (p + z), add_sub_cancel_left, norm_sub_rev (p + z) q,
    norm_sub_rev (p + z) r] at hc
  exact hz.not_ge hc

/-- Three unit directions summing to zero. -/
structure Fork (u v w : Plane) : Prop where
  left : ‖u‖ = 1
  right : ‖v‖ = 1
  stem : ‖w‖ = 1
  balance : u + v + w = 0

variable {u v w t : Plane}

/-- Three unit vectors in the plane with pairwise inner products at most `-1/2` form a
fork: their sum is zero. -/
theorem fork_of_bounds (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (a : inner ℝ u v ≤ -(1 / 2 : ℝ)) (b : inner ℝ u w ≤ -(1 / 2 : ℝ))
    (c : inner ℝ v w ≤ -(1 / 2 : ℝ)) : Fork u v w := by
  refine ⟨hu, hv, hw, ?_⟩
  have h := norm_add_sq_real (u + v) w
  rw [inner_add_left, norm_add_sq_real u v] at h
  rw [← norm_eq_zero]
  nlinarith [norm_nonneg (u + v + w)]

/-- Swapping the first two directions of a fork gives a fork. -/
theorem Fork.swap (h : Fork u v w) : Fork v u w :=
  ⟨h.right, h.left, h.stem, by rw [add_comm v, h.balance]⟩

/-- If `(u, v, w)` is a fork, so is `(v, w, u)`. -/
theorem Fork.rotate (h : Fork u v w) : Fork v w u :=
  ⟨h.right, h.stem, h.left, by rw [add_comm _ u, ← add_assoc, h.balance]⟩

/-- Negating all three directions of a fork gives a fork. -/
theorem Fork.neg (h : Fork u v w) : Fork (-u) (-v) (-w) :=
  ⟨by simp [h.left], by simp [h.right], by simp [h.stem],
    by rw [← neg_add, ← neg_add, h.balance, neg_zero]⟩

/-- The first two directions of a fork have inner product `-1/2`. -/
theorem Fork.angle (h : Fork u v w) : inner ℝ u v = -(1 / 2 : ℝ) := by
  have eq : u + v = -w := eq_neg_of_add_eq_zero_left h.balance
  have hs := norm_add_sq_real u v
  rw [eq, norm_neg, h.left, h.right, h.stem] at hs
  linarith

/-- No vector has inner product at most `-1/2` with all three directions of a fork. -/
theorem Fork.no_fourth (h : Fork u v w) (a : inner ℝ u t ≤ -(1 / 2 : ℝ))
    (b : inner ℝ v t ≤ -(1 / 2 : ℝ)) (c : inner ℝ w t ≤ -(1 / 2 : ℝ)) : False := by
  have hz : inner ℝ (u + v + w) t = 0 := by rw [h.balance, inner_zero_left]
  rw [inner_add_left, inner_add_left] at hz
  linarith

/-- A further unit direction making a 120 degree angle with the stem of a planar
fork is one of the two outgoing directions. -/
theorem Fork.exits (h : Fork u v w) (ht : ‖t‖ = 1) (ha : inner ℝ w t = -(1 / 2 : ℝ)) :
    t = u ∨ t = v := by
  -- The Gram determinant of the stem, the first arm and the proposed exit vanishes.
  have he : ‖w‖ ^ 2 * ‖u‖ ^ 2 * ‖t‖ ^ 2 + 2 * inner ℝ w u * inner ℝ w t * inner ℝ u t =
      ‖w‖ ^ 2 * inner ℝ u t ^ 2 + ‖u‖ ^ 2 * inner ℝ w t ^ 2 + ‖t‖ ^ 2 * inner ℝ w u ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    ring
  rw [h.stem, h.left, ht, h.rotate.rotate.angle, ha] at he
  have hz : (inner ℝ u t - 1) * (inner ℝ u t + 1 / 2) = 0 := by nlinarith
  have eq (x : Plane) (hx : ‖x‖ = 1) (hxt : inner ℝ x t = 1) : t = x := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hs := norm_sub_sq_real t x
    rw [ht, hx, real_inner_comm, hxt] at hs
    nlinarith
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · exact Or.inl (eq _ h.left (by linarith))
  · have hb : inner ℝ (u + v + w) t = 0 := by rw [h.balance, inner_zero_left]
    rw [inner_add_left, inner_add_left] at hb
    exact Or.inr (eq _ h.right (by linarith))

/-- The doubled coordinate frame sending (2,0) to the stem and (-1,1) to the first arm. -/
noncomputable def Fork.frame (h : Fork u v w) : Frame where
  vec :=
    { toFun := fun x => ((x.1 + x.2) / 2) • w + x.2 • u
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; module
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        module }
  metric := by
    rintro ⟨x, y⟩
    change 4 * ‖((x + y) / 2) • w + y • u‖ ^ 2 = x ^ 2 + 3 * y ^ 2
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, h.rotate.rotate.angle, h.left, h.stem,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring

/-- The frame of a fork `(u, v, w)` sends the two vectors of `dirs false` to `v` and `-w`,
and those of `dirs true` to `w` and `-v`, in order. -/
theorem Fork.rays (h : Fork u v w) :
    h.frame.atInt (dirs false).1 = v ∧ h.frame.atInt (dirs false).2 = -w ∧
    h.frame.atInt (dirs true).1 = w ∧ h.frame.atInt (dirs true).2 = -v := by
  have he : v = -(u + w) := eq_neg_of_add_eq_zero_left (by
    rw [← add_assoc, add_comm v, h.balance])
  norm_num [Frame.atInt, Fork.frame, dirs]
  rw [he]
  constructor <;> module

private theorem Fork.chord (h : Fork u v w) (a b : ℝ) :
    ‖a • u - b • v‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, h.angle, h.left, h.right, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private theorem chord_le {x a b : ℝ} (h : x ^ 2 = a ^ 2 + a * b + b ^ 2)
    (ha : 0 ≤ a) (hab : a ≤ b) : x ≤ b + 733 / 1000 * a := by
  have hs : x ^ 2 ≤ (b + 733 / 1000 * a) ^ 2 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]
  nlinarith

/-- With the shortest of three arms first, the discounted price of both chords
from it is bounded by the total length of the three nonnegative arms. -/
theorem Fork.two_chords (h : Fork u v w) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hac : a ≤ c) :
    206 * (‖a • u - b • v‖ + ‖a • u - c • w‖) ≤ 250 * (a + b + c) := by
  have huv := chord_le (h.chord a b) ha hab
  have huw := chord_le (h.rotate.rotate.swap.chord a c) ha hac
  linarith

/-- A cherry with shorter arm a and other arm b can be replaced by the discounted
tip chord and a full link from the shorter tip to the end of its stem c if all
lengths are nonnegative and either b ≥ 3a or c ≥ 5a. -/
theorem Fork.shortcut (h : Fork u v w) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (big : 3 * a ≤ b ∨ 5 * a ≤ c) :
    206 * ‖a • u - b • v‖ + 250 * ‖a • u - c • w‖ ≤ 250 * (a + b + c) := by
  rcases big with hb | hc'
  · have h₁ : 206 * ‖a • u - b • v‖ ≤ 250 * b := by
      apply (sq_le_sq₀ (by positivity) (by have := ha.trans hab; positivity)).mp
      rw [mul_pow, h.chord]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hb),
        mul_nonneg (ha.trans hab) (sub_nonneg.mpr hb)]
    have h₂ := norm_sub_le (a • u) (c • w)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
      h.left, h.stem] at h₂
    linarith
  · have h₁ := chord_le (h.chord a b) ha hab
    have h₂ : ‖a • u - c • w‖ ≤ c + 57 / 100 * a := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [h.rotate.rotate.swap.chord]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hc')]
    linarith

end MathlibExt.Geometry.SteinerRatio
