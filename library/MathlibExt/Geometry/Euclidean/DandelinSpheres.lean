/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dandelin spheres for elliptic sections of a cone

A plane meeting a single nappe of a right circular cone at an angle strictly larger than the
half-angle cuts out an ellipse. The foci are the contacts with the two inscribed spheres.
We compute the centres on the axis, use squared distances to the plane and ray contacts, and
prove both inclusions in the focal-sum characterization. The circular case has coincident foci.
The calculation holds in any real inner-product space, in particular in Euclidean three-space.

## References

* K. S. Kedlaya, [Geometry Unbound](https://kskedlaya.org/geometryunbound/gu-060118.pdf),
  Theorem 11.3.1 and Dandelin's tangent-segment argument. Here the tangent lengths and the
  converse are obtained by an inner-product calculation.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The single nappe of a right circular cone, with apex `a`, unit axis `v` and half-angle `θ`. -/
def circularConeNappe (a v : V) (θ : ℝ) : Set V :=
  {x | ⟪x - a, v⟫ = ‖x - a‖ * Real.cos θ}

/-- The plane of signed offset `b` from `a`, with unit normal `n`. -/
def coneSectionPlane (a n : V) (b : ℝ) : Set V := {x | ⟪x - a, n⟫ = b}

/-- A Dandelin focus is the unique plane contact of a positive-radius sphere centred at
`a + t • v`, for `t > 0`, with radius `t * sin θ`. The sphere meets every unit cone ray
in just one point, at distance `t * cos θ` from the apex. -/
def IsDandelinFocus (a v n : V) (θ b : ℝ) (f : V) : Prop :=
  ∃ t : ℝ, 0 < t ∧ 0 < Real.sin θ * t ∧
    coneSectionPlane a n b ∩ Metric.sphere (a + t • v) (Real.sin θ * t) = {f} ∧
    ∀ w : V, ‖w‖ = 1 → ⟪w, v⟫ = Real.cos θ →
      ((fun r : ℝ => a + r • w) '' Ici 0) ∩ Metric.sphere (a + t • v) (Real.sin θ * t) =
        {a + (Real.cos θ * t) • w}

private theorem norm_sub_axis_sq (q v : V) (hv : ‖v‖ = 1) (t : ℝ) :
    ‖q - t • v‖ ^ 2 = ‖q‖ ^ 2 - 2 * t * ⟪q, v⟫ + t ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
  ring

private theorem axis_dist_sq (a v x : V) (hv : ‖v‖ = 1) (t : ℝ) :
    dist x (a + t • v) ^ 2 = ‖x - a‖ ^ 2 - 2 * t * ⟪x - a, v⟫ + t ^ 2 := by
  rw [dist_eq_norm, show x - (a + t • v) = x - a - t • v by abel]
  exact norm_sub_axis_sq (x - a) v hv t

private noncomputable def planeFocus (a v n : V) (b t : ℝ) : V :=
  a + t • v + (b - ⟪v, n⟫ * t) • n

private theorem planeFocus_mem (a v n : V) (hn : ‖n‖ = 1) (b t : ℝ) :
    planeFocus a v n b t ∈ coneSectionPlane a n b := by
  change ⟪planeFocus a v n b t - a, n⟫ = b
  rw [show planeFocus a v n b t - a = t • v + (b - ⟪v, n⟫ * t) • n by
    unfold planeFocus; abel, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn]
  ring

private theorem planeFocus_dist_sq (a v n x : V) (hn : ‖n‖ = 1) (b t : ℝ)
    (hx : x ∈ coneSectionPlane a n b) :
    dist x (planeFocus a v n b t) ^ 2 = dist x (a + t • v) ^ 2 - (b - ⟪v, n⟫ * t) ^ 2 := by
  let q := x - a - t • v
  have hq : ⟪q, n⟫ = b - ⟪v, n⟫ * t := by
    change ⟪x - a, n⟫ = b at hx
    dsimp only [q]
    rw [inner_sub_left, real_inner_smul_left, hx, mul_comm t]
  rw [dist_eq_norm, dist_eq_norm,
    show x - planeFocus a v n b t = q - (b - ⟪v, n⟫ * t) • n by unfold planeFocus q; abel,
    show x - (a + t • v) = q by unfold q; abel,
    norm_sub_axis_sq q n hn, hq]
  ring

private theorem sphere_plane_contact (a v n : V) (hn : ‖n‖ = 1) (b t r : ℝ)
    (hr : |b - ⟪v, n⟫ * t| = r) :
    coneSectionPlane a n b ∩ Metric.sphere (a + t • v) r = {planeFocus a v n b t} := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    have he := planeFocus_dist_sq a v n x hn b t hx
    rw [Metric.mem_sphere] at hx'
    rw [hx'] at he
    have hs := congrArg (fun z : ℝ => z ^ 2) hr
    rw [sq_abs] at hs
    have hd : dist x (planeFocus a v n b t) = 0 := by
      nlinarith [dist_nonneg (x := x) (y := planeFocus a v n b t)]
    exact mem_singleton_iff.mpr (dist_eq_zero.mp hd)
  · intro hx
    obtain rfl := mem_singleton_iff.mp hx
    refine ⟨planeFocus_mem a v n hn b t, ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm,
      show planeFocus a v n b t - (a + t • v) = (b - ⟪v, n⟫ * t) • n by
        unfold planeFocus; abel,
      norm_smul, Real.norm_eq_abs, hn, mul_one]
    exact hr

private theorem sphere_ray_contact (a v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {c s t : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) (hcs : c ^ 2 + s ^ 2 = 1)
    (hwv : ⟪w, v⟫ = c) :
    ((fun r : ℝ => a + r • w) '' Ici 0) ∩ Metric.sphere (a + t • v) (s * t) =
      {a + (c * t) • w} := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      dist (a + r • w) (a + t • v) ^ 2 = (s * t) ^ 2 + (r - c * t) ^ 2 := by
    rw [axis_dist_sq a v _ hv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      hw, mul_one, real_inner_smul_left, hwv]
    nlinarith [congrArg (fun u : ℝ => u * t ^ 2) hcs]
  ext x
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hx⟩
    have he := hd r hr
    rw [Metric.mem_sphere] at hx
    rw [hx] at he
    have hzero : r = c * t := by nlinarith
    exact mem_singleton_iff.mpr (by rw [hzero])
  · intro hx
    obtain rfl := mem_singleton_iff.mp hx
    refine ⟨⟨c * t, mul_nonneg hc ht, rfl⟩, ?_⟩
    rw [Metric.mem_sphere]
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs ht)).mp
    rw [hd _ (mul_nonneg hc ht), sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]

private theorem cone_plane_bound (a v n x : V) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    {b c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hx : x ∈ coneSectionPlane a n b) (hxv : ⟪x - a, v⟫ = ‖x - a‖ * c) :
    |b - ⟪v, n⟫ * (‖x - a‖ / c)| ≤ s * (‖x - a‖ / c) := by
  let t := ‖x - a‖ / c
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hc.le
  have hlen : ‖x - a‖ = c * t := by
    dsimp [t]
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
  have hnr : ‖x - a - t • v‖ = s * t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs ht)).mp
    rw [norm_sub_axis_sq _ v hv, hxv, hlen]
    nlinarith [congrArg (fun u : ℝ => u * t ^ 2) hcs]
  have h := abs_real_inner_le_norm (x - a - t • v) n
  change ⟪x - a, n⟫ = b at hx
  rw [inner_sub_left, real_inner_smul_left, hx, hnr, hn, mul_one, mul_comm t] at h
  exact h

private theorem dandelin_oriented (a v n : V) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1) (θ b : ℝ)
    (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) (hangle : Real.sin θ < ⟪v, n⟫)
    (hb : b ≠ 0) (hne : (coneSectionPlane a n b ∩ circularConeNappe a v θ).Nonempty) :
    ∃ f₁ f₂ : V, ∃ A : ℝ, dist f₁ f₂ < 2 * A ∧
      coneSectionPlane a n b ∩ circularConeNappe a v θ =
        {x ∈ coneSectionPlane a n b | dist x f₁ + dist x f₂ = 2 * A} ∧
      IsDandelinFocus a v n θ b f₁ ∧ IsDandelinFocus a v n θ b f₂ := by
  let u := ⟪v, n⟫
  let c := Real.cos θ
  let s := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := by simpa only [c, s, add_comm] using Real.sin_sq_add_cos_sq θ
  have hum : 0 < u - s := sub_pos.mpr hangle
  have hup : 0 < u + s := by linarith
  have bound (x : V) (hx : x ∈ coneSectionPlane a n b) (hy : x ∈ circularConeNappe a v θ) :
      (u - s) * (‖x - a‖ / c) ≤ b ∧ b ≤ (u + s) * (‖x - a‖ / c) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (cone_plane_bound a v n x hv hn hc hs.le hcs hx hy)
    constructor <;> linarith
  have hb' : 0 < b := by
    obtain ⟨x, hx, hy⟩ := hne
    have hnonneg : 0 ≤ (u - s) * (‖x - a‖ / c) :=
      mul_nonneg hum.le (div_nonneg (norm_nonneg _) hc.le)
    exact lt_of_le_of_ne (hnonneg.trans (bound x hx hy).1) (Ne.symm hb)
  let t₁ := b / (u + s)
  let t₂ := b / (u - s)
  let D := t₂ - t₁
  let f₁ := planeFocus a v n b t₁
  let f₂ := planeFocus a v n b t₂
  have ht₁ : 0 < t₁ := div_pos hb' hup
  have ht₂ : 0 < t₂ := div_pos hb' hum
  have h₁ : t₁ * (u + s) = b := div_mul_cancel₀ _ hup.ne'
  have h₂ : t₂ * (u - s) = b := div_mul_cancel₀ _ hum.ne'
  have hD : 0 < D := by
    change 0 < t₂ - t₁
    apply sub_pos.mpr
    apply (lt_div_iff₀ hum).2
    nlinarith [mul_pos ht₁ hs]
  have hr₁ : |b - u * t₁| = s * t₁ := by
    rw [show b - u * t₁ = s * t₁ by linarith, abs_of_pos (mul_pos hs ht₁)]
  have hr₂ : |b - u * t₂| = s * t₂ := by
    rw [show b - u * t₂ = -(s * t₂) by linarith, abs_neg, abs_of_pos (mul_pos hs ht₂)]
  have contact (t : ℝ) (ht : 0 < t) (hr : |b - u * t| = s * t) :
      IsDandelinFocus a v n θ b (planeFocus a v n b t) :=
    ⟨t, ht, mul_pos hs ht, sphere_plane_contact a v n hn b t _ hr,
      fun w hw hwv => sphere_ray_contact a v w hv hw hc.le hs.le ht.le hcs hwv⟩
  have gap : dist f₁ f₂ < c * D := by
    rw [dist_comm, dist_eq_norm, show f₂ - f₁ = D • (v - u • n) by
      unfold f₂ f₁ planeFocus D u; module, norm_smul, Real.norm_eq_abs, abs_of_pos hD]
    rw [mul_comm c D]
    apply mul_lt_mul_of_pos_left _ hD
    have hq := norm_sub_axis_sq v n hn u
    rw [hv] at hq
    change ‖v - u • n‖ ^ 2 = 1 ^ 2 - 2 * u * u + u ^ 2 at hq
    by_contra! hh
    have he := mul_pos hum (show 0 < u + s from hup)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (add_nonneg (norm_nonneg (v - u • n)) hc.le)]
  have fd (x : V) (hx : x ∈ coneSectionPlane a n b) (t : ℝ) (hr : |b - u * t| = s * t) :
      dist x (planeFocus a v n b t) ^ 2 =
        ‖x - a‖ ^ 2 - 2 * t * ⟪x - a, v⟫ + c ^ 2 * t ^ 2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) hr
    rw [sq_abs] at h
    rw [planeFocus_dist_sq a v n x hn b t hx, axis_dist_sq a v x hv t]
    change _ - (b - u * t) ^ 2 = _
    nlinarith [congrArg (fun u : ℝ => u * t ^ 2) hcs]
  refine ⟨f₁, f₂, c * D / 2, ?_, ?_, contact t₁ ht₁ hr₁, contact t₂ ht₂ hr₂⟩
  · convert gap using 1; ring
  have hsem : 2 * (c * D / 2) = c * D := by ring
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    rw [hsem]
    obtain ⟨hl, hu⟩ := bound x hx hy
    have hlow : c * t₁ ≤ ‖x - a‖ := by
      have hh : t₁ ≤ ‖x - a‖ / c := (div_le_iff₀ hup).mpr (by linarith)
      rw [le_div_iff₀ hc] at hh
      simpa only [mul_comm] using hh
    have hhigh : ‖x - a‖ ≤ c * t₂ := by
      have hh : ‖x - a‖ / c ≤ t₂ := (le_div_iff₀ hum).mpr (by linarith)
      rw [div_le_iff₀ hc] at hh
      simpa only [mul_comm] using hh
    change ⟪x - a, v⟫ = ‖x - a‖ * c at hy
    have hd₁ : dist x f₁ = ‖x - a‖ - c * t₁ := by
      apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hlow)).mp
      dsimp only [f₁]
      rw [fd x hx t₁ hr₁, hy]
      ring
    have hd₂ : dist x f₂ = c * t₂ - ‖x - a‖ := by
      apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hhigh)).mp
      dsimp only [f₂]
      rw [fd x hx t₂ hr₂, hy]
      ring
    rw [hd₁, hd₂]
    dsimp only [D]
    ring
  · rintro ⟨hx, hsum⟩
    rw [hsem] at hsum
    refine ⟨hx, ?_⟩
    let r := ‖x - a‖
    let p := ⟪x - a, v⟫
    let d₁ := dist x f₁
    let d₂ := dist x f₂
    change d₁ + d₂ = c * D at hsum
    have hs₁ : d₁ ^ 2 = r ^ 2 - 2 * t₁ * p + c ^ 2 * t₁ ^ 2 := fd x hx t₁ hr₁
    have hs₂ : d₂ ^ 2 = r ^ 2 - 2 * t₂ * p + c ^ 2 * t₂ ^ 2 := fd x hx t₂ hr₂
    have hdiff : (d₁ - d₂) * c = 2 * p - c ^ 2 * (t₁ + t₂) := by
      apply mul_right_cancel₀ hD.ne'
      calc
        (d₁ - d₂) * c * D = (d₁ - d₂) * (d₁ + d₂) := by rw [hsum]; ring
        _ = d₁ ^ 2 - d₂ ^ 2 := by ring
        _ = (2 * p - c ^ 2 * (t₁ + t₂)) * D := by
          rw [hs₁, hs₂]
          dsimp only [D]
          ring
    have hp : p = c * (d₁ + c * t₁) := by
      have he := congrArg (fun z : ℝ => c * z) hsum
      dsimp only [D] at he
      nlinarith only [he, hdiff]
    rw [hp] at hs₁
    have heq : r = d₁ + c * t₁ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (add_nonneg dist_nonneg (mul_nonneg hc.le ht₁.le))).mp
      nlinarith only [hs₁]
    change p = r * c
    rw [hp, ← heq, mul_comm]

/-- **Dandelin spheres.** A plane not through the apex that meets the single nappe of a right
circular cone at an angle strictly greater than the half-angle cuts out exactly an ellipse.
The distance between its foci is strictly smaller than the prescribed sum `2 * A`, and each
focus is the contact point of a sphere tangent to the plane and to every cone generator.
Coincident foci are allowed in the circular case. -/
theorem dandelin_spheres (a v n : V) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1) (θ b : ℝ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (hb : b ≠ 0)
    (hangle : Real.sin θ < |⟪v, n⟫|)
    (hne : (coneSectionPlane a n b ∩ circularConeNappe a v θ).Nonempty) :
    ∃ f₁ f₂ : V, ∃ A : ℝ, dist f₁ f₂ < 2 * A ∧
      coneSectionPlane a n b ∩ circularConeNappe a v θ =
        {x ∈ coneSectionPlane a n b | dist x f₁ + dist x f₂ = 2 * A} ∧
      IsDandelinFocus a v n θ b f₁ ∧ IsDandelinFocus a v n θ b f₂ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos] : θ < Real.pi)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  by_cases h : 0 ≤ ⟪v, n⟫
  · exact dandelin_oriented a v n hv hn θ b hc hs
      (by simpa only [abs_of_nonneg h] using hangle) hb hne
  have hp : coneSectionPlane a (-n) (-b) = coneSectionPlane a n b := by
    ext x
    simp [coneSectionPlane]
  have hw (f : V) : IsDandelinFocus a v (-n) θ (-b) f ↔ IsDandelinFocus a v n θ b f := by
    unfold IsDandelinFocus
    rw [hp]
  have hangle' : Real.sin θ < ⟪v, -n⟫ := by
    simpa only [inner_neg_right, abs_of_neg (lt_of_not_ge h)] using hangle
  obtain ⟨f₁, f₂, A, he, hs0, hf₁, hf₂⟩ :=
    dandelin_oriented a v (-n) hv (by simpa only [norm_neg] using hn) θ (-b) hc hs hangle'
      (neg_ne_zero.mpr hb) (by rwa [hp])
  rw [hp] at hs0
  exact ⟨f₁, f₂, A, he, hs0, (hw _).mp hf₁, (hw _).mp hf₂⟩

end EuclideanGeometry
