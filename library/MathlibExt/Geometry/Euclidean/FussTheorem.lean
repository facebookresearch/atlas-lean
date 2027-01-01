/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Euclidean.PitotTheorem
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.LinearCombination

/-!
# Fuss's theorem for bicentric quadrilaterals

The proof uses tangent lengths at the vertices and resolves the circumcenter in the
orthogonal frame of one side and its radius of contact.

## References

* R. A. Johnson, *Modern Geometry* (1929), §125, pp. 95–96.
-/

public section

open AffineSubspace EuclideanGeometry Module
open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace EuclideanGeometry.Sphere

private theorem fuss_algebra {a b c r x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hac : a * c = r ^ 2) (hx : 2 * x = b - a)
    (hy : 4 * b * r * y = (b + c) * (b ^ 2 + r ^ 2) + (a + b) * (r ^ 2 - b ^ 2)) :
    let R₂ := (x + a) ^ 2 + y ^ 2
    let d₂ := x ^ 2 + (y - r) ^ 2
    d₂ < R₂ ∧ (R₂ - d₂) ^ 2 = 2 * r ^ 2 * (R₂ + d₂) := by
  let K := a * b + 2 * r * y - r ^ 2
  have hc : c = r ^ 2 / a := (eq_div_iff ha.ne').mpr ((mul_comm c a).trans hac)
  have hK : 2 * a * b * K = (a ^ 2 + r ^ 2) * (b ^ 2 + r ^ 2) := by
    dsimp only [K]
    linear_combination a * hy + (b ^ 2 + r ^ 2) * hac
  have hpos : 0 < K :=
    pos_of_mul_pos_right (by rw [hK]; positivity) (by positivity : 0 ≤ 2 * a * b)
  dsimp only
  have hd : (x + a) ^ 2 + y ^ 2 - (x ^ 2 + (y - r) ^ 2) = K := by
    dsimp only [K]
    linear_combination a * hx
  refine ⟨sub_pos.mp (by simpa only [hd] using hpos), ?_⟩
  rw [hd]
  have hx' : x = (b - a) / 2 := by linarith
  have hy' : y = ((b + r ^ 2 / a) * (b ^ 2 + r ^ 2) +
      (a + b) * (r ^ 2 - b ^ 2)) / (4 * b * r) := by
    rw [eq_div_iff (by positivity : 4 * b * r ≠ 0), mul_comm y, ← hc]
    exact hy
  dsimp only [K]
  rw [hx', hy']
  field_simp [ha.ne', hb.ne', hr.ne']; ring


variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

variable [Fact (Module.finrank ℝ V = 2)]

/-- In a real inner product space of dimension two, let `u` and `v` be distinct unit vectors with
the same inner product `t` with `p`, where `‖p‖ ^ 2 = r ^ 2 + t ^ 2` and `0 < r`. Then
`u + v = (2 * t / (r ^ 2 + t ^ 2)) • p`. -/
private theorem unit_sum_of_inner_eq {p u v : V} {r t : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : u ≠ v) (hpu : ⟪p, u⟫ = t) (hpv : ⟪p, v⟫ = t)
    (hp : ‖p‖ ^ 2 = r ^ 2 + t ^ 2) : u + v = (2 * t / (r ^ 2 + t ^ 2)) • p := by
  have hden : r ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hden (by rw [← hp, norm_zero, zero_pow two_ne_zero])
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp <|
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero (𝕜 := ℝ) (u := u + v)
      (sub_ne_zero.mpr huv) hp0
      (by rw [real_inner_comm, real_inner_add_sub_eq_zero_iff, hu, hv])
      (by rw [inner_sub_left, real_inner_comm, hpu, real_inner_comm, hpv, sub_self])
  have h := congrArg (⟪p, ·⟫) hk
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right, hpu, hpv, hp] at h
  rw [← hk, (eq_div_iff hden).mpr (h.trans (two_mul t).symm)]

private theorem inner_unit_pair_of_equal_contact
    {p u v : V} {r t : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hpu : ⟪p, u⟫ = t) (hpv : ⟪p, v⟫ = t)
    (hp : ‖p‖ ^ 2 = r ^ 2 + t ^ 2) :
    ⟪u, v⟫ = (t ^ 2 - r ^ 2) / (r ^ 2 + t ^ 2) := by
  have h := congrArg (⟪u, ·⟫) (unit_sum_of_inner_eq hr hu hv huv hpu hpv hp)
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
    real_inner_comm p u, hpu] at h
  have hden : r ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp at h ⊢
  linear_combination h

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem vsub_eq_dist_smul_unit_of_wbtw {a b t : P} (ht : Wbtw ℝ a t b) :
    (t -ᵥ a : V) = dist a t • NormedSpace.normalize (b -ᵥ a : V) := by
  rcases ht with ⟨z, hz, rfl⟩
  rw [AffineMap.lineMap_apply, vadd_vsub, dist_comm a,
    dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1,
    mul_smul, NormedSpace.norm_smul_normalize]

omit [Fact (Module.finrank ℝ V = 2)] in
/-- If a sphere is tangent at `t` to the line through `a` and `b`, then the normalized vector from
`a` to `b` is orthogonal to the vector from `t` to the center. -/
private theorem inner_unit_side_center_vsub_contact {s : Sphere P} {a b t : P}
    (h : s.IsTangentAt t line[ℝ, a, b]) :
    ⟪NormedSpace.normalize (b -ᵥ a : V), (s.center -ᵥ t : V)⟫ = 0 := by
  rw [NormedSpace.normalize, real_inner_smul_left, ← neg_vsub_eq_vsub_rev t s.center,
    ← vsub_sub_vsub_cancel_right b a t, inner_neg_right, inner_sub_left,
    h.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ a b),
    h.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ a b), sub_self, neg_zero, mul_zero]

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem inner_unit_ray_eq_dist_of_tangent {s : Sphere P} {a b t : P}
    (h : s.IsTangentAt t line[ℝ, a, b]) (ht : Wbtw ℝ a t b) (hab : b ≠ a) :
    ⟪s.center -ᵥ a, NormedSpace.normalize (b -ᵥ a : V)⟫ = dist a t := by
  rw [← vsub_add_vsub_cancel s.center t a, inner_add_left, real_inner_comm,
    inner_unit_side_center_vsub_contact h, zero_add, vsub_eq_dist_smul_unit_of_wbtw ht,
    real_inner_smul_left, real_inner_self_eq_norm_sq,
    NormedSpace.norm_normalize (vsub_ne_zero.mpr hab), one_pow, mul_one]

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem unit_rays_ne {a b d : P} (h : ¬ Collinear ℝ ({b, a, d} : Set P)) :
    NormedSpace.normalize (b -ᵥ a : V) ≠ NormedSpace.normalize (d -ᵥ a : V) := fun he ↦
  h <| collinear_of_angle_eq_zero <| by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.angle_normalize_left, he,
      InnerProductGeometry.angle_normalize_left,
      InnerProductGeometry.angle_self (vsub_ne_zero.mpr (ne₂₃_of_not_collinear h).symm)]

private theorem cos_vertex_angle_of_tangent_contacts
    {s : Sphere P} {a b d t q : P} (hs : 0 < s.radius) (hb : b ≠ a) (hd : d ≠ a)
    (hn : ¬ Collinear ℝ ({b, a, d} : Set P))
    (ht : s.IsTangentAt t line[ℝ, a, b]) (hq : s.IsTangentAt q line[ℝ, a, d])
    (htb : Wbtw ℝ a t b) (hqd : Wbtw ℝ a q d) :
    Real.cos (∠ b a d) = (dist a t ^ 2 - s.radius ^ 2) / (s.radius ^ 2 + dist a t ^ 2) := by
  have he := ht.dist_eq_of_mem_of_mem hq (left_mem_affineSpan_pair ℝ a b)
    (left_mem_affineSpan_pair ℝ a d)
  have hu := NormedSpace.norm_normalize (vsub_ne_zero.mpr hb : (b -ᵥ a : V) ≠ 0)
  have hv := NormedSpace.norm_normalize (vsub_ne_zero.mpr hd : (d -ᵥ a : V) ≠ 0)
  have hp := ht.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ a b)
  rw [dist_comm a s.center, dist_eq_norm_vsub V] at hp
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.angle_normalize_left,
    ← InnerProductGeometry.angle_normalize_right,
    ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv]
  exact inner_unit_pair_of_equal_contact hs hu hv (unit_rays_ne hn)
    (inner_unit_ray_eq_dist_of_tangent ht htb hb)
    ((inner_unit_ray_eq_dist_of_tangent hq hqd hd).trans he.symm) hp

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem sphere_not_collinear_of_mem_distinct {s : Sphere P} {a b c : P}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set P) :=
  affineIndependent_iff_not_collinear_set.mp
    ((cospherical_iff_exists_sphere.mpr ⟨s, Set.Subset.rfl⟩).affineIndependent_of_mem_of_ne
      ha hb hc hab hac hbc)

private theorem cos_opposite_angles_sum_zero
    [Oriented ℝ V (Fin 2)] {a b c d : P} (s : Sphere P)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hba : b ≠ a) (hda : d ≠ a) (hbc : b ≠ c) (hdc : d ≠ c) (hbd : b ≠ d)
    {p : P} (hac : Sbtw ℝ a p c) (hbd' : Sbtw ℝ b p d) :
    Real.cos (∠ b a d) + Real.cos (∠ b c d) = 0 := by
  have hnc : ¬ Collinear ℝ ({b, a, d} : Set P) :=
    sphere_not_collinear_of_mem_distinct hb ha hd hba hbd hda.symm
  have han : a ∉ line[ℝ, b, d] := fun hh ↦ hnc (collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ b d) hh (right_mem_affineSpan_pair ℝ b d))
  have hsign := (hac.sOppSide_of_notMem_of_mem han hbd'.wbtw.mem_affineSpan).oangle_sign_eq_neg
    (left_mem_affineSpan_pair ℝ b d) (right_mem_affineSpan_pair ℝ b d)
  have hsum := Real.Angle.eq_add_pi_of_two_zsmul_eq_of_sign_eq_neg (∡ b c d) (∡ b a d)
    (two_zsmul_oangle_eq hb hc ha hd hbc.symm hdc.symm hba.symm hda.symm) hsign
    (oangle_sign_eq_zero_iff_collinear.not.mpr hnc)
  rw [← cos_oangle_eq_cos_angle hba hda, ← cos_oangle_eq_cos_angle hbc hdc,
    hsum, Real.Angle.cos_add_pi, add_neg_cancel]

private theorem product_eq_radius_sq_of_opposite_cos {a c r : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 < r)
    (h : (a ^ 2 - r ^ 2) / (r ^ 2 + a ^ 2) + (c ^ 2 - r ^ 2) / (r ^ 2 + c ^ 2) = 0) :
    a * c = r ^ 2 := by
  have h₁ : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h₂ : r ^ 2 + c ^ 2 ≠ 0 := by positivity
  field_simp [h₁, h₂] at h
  have hs : (a * c) ^ 2 = (r ^ 2) ^ 2 := by
    linear_combination h / 2
  exact (sq_eq_sq₀ (mul_nonneg ha hc) (sq_nonneg r)).mp hs

private theorem norm_sq_of_orthonormal_pair (ρ : Orientation ℝ V (Fin 2))
    {u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : ⟪u, n⟫ = 0) (v : V) :
    ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + ⟪n, v⟫ ^ 2 := by
  have h₁ := ρ.inner_sq_add_areaForm_sq u n
  have h₂ := ρ.inner_sq_add_areaForm_sq u v
  have h₃ := ρ.inner_mul_inner_add_areaForm_mul_areaForm u n v
  rw [hu, h] at h₁ h₃
  rw [hu] at h₂
  rw [hn] at h₁
  linear_combination (⟪n, v⟫ + ρ.areaForm u n * ρ.areaForm u v) * h₃ - h₂ -
    ρ.areaForm u v ^ 2 * h₁

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem twice_inner_unit_chord {s : Sphere P} {a b : P}
    (ha : a ∈ s) (hb : b ∈ s) (hne : b ≠ a) :
    2 * ⟪NormedSpace.normalize (b -ᵥ a : V), (s.center -ᵥ a : V)⟫ = dist a b := by
  have hd : ‖(b -ᵥ a : V)‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hne)
  have h := norm_sub_sq_real (s.center -ᵥ a : V) (b -ᵥ a)
  rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V,
    mem_sphere'.mp ha, mem_sphere'.mp hb, real_inner_comm] at h
  rw [NormedSpace.normalize, real_inner_smul_left, dist_eq_norm_vsub' V]
  field_simp
  linear_combination h

private theorem contact_dist_pos {s : Sphere P} {a b d t q : P}
    (hr : 0 < s.radius) (hb : b ≠ a) (hd : d ≠ a)
    (hn : ¬ Collinear ℝ ({b, a, d} : Set P))
    (ht : s.IsTangentAt t line[ℝ, a, b]) (hq : s.IsTangentAt q line[ℝ, a, d])
    (htb : Wbtw ℝ a t b) (hqd : Wbtw ℝ a q d) : 0 < dist a t := by
  apply lt_of_le_of_ne dist_nonneg
  intro hzero
  have hcos := cos_vertex_angle_of_tangent_contacts hr hb hd hn ht hq htb hqd
  have hr0 : s.radius ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [← hzero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_sub, neg_div,
    div_self hr0] at hcos
  exact hn (collinear_of_angle_eq_pi (EuclideanGeometry.cos_eq_neg_one_iff_angle_eq_pi.mp hcos))

private theorem fuss_of_contact_coordinates (ρ : Orientation ℝ V (Fin 2))
    {s i : Sphere P} {a b c t q : P}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hba : b ≠ a) (hcb : c ≠ b) (hn : ¬ Collinear ℝ ({a, b, c} : Set P))
    (hr : 0 < i.radius) (ht : i.IsTangentAt t line[ℝ, a, b]) (hq : i.IsTangentAt q line[ℝ, b, c])
    (htb : Wbtw ℝ a t b) (hqc : Wbtw ℝ b q c)
    (ha' : 0 < dist a t) (hb' : 0 < dist b t)
    (hprod : dist a t * dist c q = i.radius ^ 2) :
    dist i.center s.center ^ 2 < s.radius ^ 2 ∧
      (s.radius ^ 2 - dist i.center s.center ^ 2) ^ 2 =
        2 * i.radius ^ 2 * (s.radius ^ 2 + dist i.center s.center ^ 2) := by
  let α := dist a t
  let β := dist b t
  let γ := dist c q
  let r := i.radius
  let u : V := NormedSpace.normalize (b -ᵥ a : V)
  let n : V := NormedSpace.normalize (i.center -ᵥ t : V)
  let w : V := NormedSpace.normalize (c -ᵥ b : V)
  let v : V := s.center -ᵥ t
  let x := ⟪u, v⟫
  let y := ⟪n, v⟫
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hba)
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hcb)
  have hnrm : ‖(i.center -ᵥ t : V)‖ = r := by
    rw [← dist_eq_norm_vsub V, dist_comm i.center t]
    exact mem_sphere.mp ht.mem_sphere
  have hnr : (i.center -ᵥ t : V) = r • n := by
    rw [← hnrm]
    exact (NormedSpace.norm_smul_normalize _).symm
  have hnu : ‖n‖ = 1 := by
    apply NormedSpace.norm_normalize
    rw [← norm_ne_zero_iff, hnrm]
    exact hr.ne'
  have horth : ⟪u, n⟫ = 0 := by
    rw [real_inner_comm]
    unfold n NormedSpace.normalize
    rw [real_inner_smul_left, real_inner_comm]
    exact mul_eq_zero_of_right _ (inner_unit_side_center_vsub_contact ht)
  have hba' : NormedSpace.normalize (a -ᵥ b : V) = -u := by
    rw [← neg_vsub_eq_vsub_rev b a, NormedSpace.normalize_neg]
  have hbq : β = dist b q := ht.dist_eq_of_mem_of_mem hq (right_mem_affineSpan_pair ℝ a b)
    (left_mem_affineSpan_pair ℝ b c)
  have hta : (t -ᵥ a : V) = α • u := vsub_eq_dist_smul_unit_of_wbtw htb
  have hbt : (b -ᵥ t : V) = β • u := by
    rw [← neg_vsub_eq_vsub_rev t b, vsub_eq_dist_smul_unit_of_wbtw htb.symm, hba',
      smul_neg, neg_neg]
  have hab' : dist a b = α + β := by
    rw [← htb.dist_add_dist, dist_comm t b]
  have hbc' : dist b c = β + γ := by
    rw [← hqc.dist_add_dist, dist_comm q c, hbq]
  have hxa : (s.center -ᵥ a : V) = v + α • u := by
    rw [← hta, vsub_add_vsub_cancel]
  have hxb : (s.center -ᵥ b : V) = v - β • u := by
    rw [← hbt]
    exact (vsub_sub_vsub_cancel_right s.center b t).symm
  have hni : (s.center -ᵥ i.center : V) = v - r • n := by
    rw [← hnr]
    exact (vsub_sub_vsub_cancel_right s.center i.center t).symm
  have hic : (i.center -ᵥ b : V) = r • n - β • u := by
    rw [← hnr, ← hbt]
    exact (vsub_sub_vsub_cancel_right i.center b t).symm
  have hselfu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hselfn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnu, one_pow]
  have htorth : ⟪n, u⟫ = 0 := by rw [real_inner_comm, horth]
  have hx : 2 * x = β - α := by
    have he := twice_inner_unit_chord ha hb hba
    change 2 * ⟪u, (s.center -ᵥ a : V)⟫ = _ at he
    rw [hxa, inner_add_right, real_inner_smul_right, hselfu, mul_one, hab'] at he
    change 2 * x = _
    linarith only [he]
  have hy : 4 * β * r * y = (β + γ) * (β ^ 2 + r ^ 2) +
      (α + β) * (r ^ 2 - β ^ 2) := by
    let p : V := i.center -ᵥ b
    have hp : ‖p‖ ^ 2 = r ^ 2 + β ^ 2 := by
      rw [← dist_eq_norm_vsub V, dist_comm]
      exact ht.dist_sq_eq_of_mem (right_mem_affineSpan_pair ℝ a b)
    have hb1 : ⟪p, -u⟫ = β := by
      rw [← hba']
      exact inner_unit_ray_eq_dist_of_tangent (by rwa [AffineSubspace.affineSpan_pair_comm])
        htb.symm hba.symm
    have hb2 : ⟪p, w⟫ = β := (inner_unit_ray_eq_dist_of_tangent hq hqc hcb).trans hbq.symm
    have hws : w = u + (2 * β / (r ^ 2 + β ^ 2)) • p := by
      rw [← unit_sum_of_inner_eq hr (by rw [norm_neg, hu]) hw (hba' ▸ unit_rays_ne hn)
        hb1 hb2 hp, add_neg_cancel_left]
    have hz := twice_inner_unit_chord hb hc hcb
    change 2 * ⟪w, (s.center -ᵥ b : V)⟫ = _ at hz
    have hdotu : ⟪u, (s.center -ᵥ b : V)⟫ = x - β := by
      rw [hxb, inner_sub_right, real_inner_smul_right, hselfu, mul_one]
    have hdotn : ⟪n, (s.center -ᵥ b : V)⟫ = y := by
      rw [hxb, inner_sub_right, real_inner_smul_right, htorth, mul_zero, sub_zero]
    have hdotp : ⟪p, (s.center -ᵥ b : V)⟫ = r * y - β * (x - β) := by
      rw [show p = r • n - β • u from hic, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, hdotn, hdotu]
    rw [hws, inner_add_left, real_inner_smul_left, hdotu, hdotp, hbc'] at hz
    have hden : r ^ 2 + β ^ 2 ≠ 0 := by positivity
    field_simp [hden] at hz
    linear_combination hz - (r ^ 2 - β ^ 2) * hx
  have hs2 : s.radius ^ 2 = (x + α) ^ 2 + y ^ 2 := by
    rw [← mem_sphere.mp ha, dist_comm a s.center, dist_eq_norm_vsub V, hxa,
      norm_sq_of_orthonormal_pair ρ hu hnu horth, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hselfu, htorth, mul_one, mul_zero, add_zero]
  have hd2 : dist i.center s.center ^ 2 = x ^ 2 + (y - r) ^ 2 := by
    rw [dist_comm i.center s.center, dist_eq_norm_vsub V, hni,
      norm_sq_of_orthonormal_pair ρ hu hnu horth, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, horth, hselfn, mul_zero, sub_zero, mul_one]
  rw [hs2, hd2]
  exact fuss_algebra ha' hb' hr hprod hx hy

/-- If four distinct vertices on an outer circle have strictly crossing diagonals and a
positive-radius incircle tangent to the closed sides, then the distance `x` between the
centers is less than the outer radius `R`, and `(R² - x²)² = 2r² (R² + x²)` for inner radius
`r`. These are the forward strict inclusion of the inner center and the radius identity in
Fuss's theorem. -/
theorem fuss_center_dist_and_radius_identity {outer inner : Sphere P} {a b c d p : P}
    (hdistinct : Function.Injective ![a, b, c, d])
    (ha : a ∈ outer) (hb : b ∈ outer) (hc : c ∈ outer) (hd : d ∈ outer)
    (hac : Sbtw ℝ a p c) (hbd : Sbtw ℝ b p d)
    (hinc : inner.IsQuadrilateralIncircle a b c d) :
    let x := dist inner.center outer.center
    x < outer.radius ∧
      (outer.radius ^ 2 - x ^ 2) ^ 2 = 2 * inner.radius ^ 2 * (outer.radius ^ 2 + x ^ 2) := by
  have hdim : Module.finrank ℝ V = 2 := Fact.out
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hdim
  let ρ : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hdim).orientation
  let _ : Oriented ℝ V (Fin 2) := ⟨ρ⟩
  have hba : b ≠ a := hdistinct.ne (by decide : (1 : Fin 4) ≠ 0)
  have hda : d ≠ a := hdistinct.ne (by decide : (3 : Fin 4) ≠ 0)
  have hbc : b ≠ c := hdistinct.ne (by decide : (1 : Fin 4) ≠ 2)
  have hdc : d ≠ c := hdistinct.ne (by decide : (3 : Fin 4) ≠ 2)
  have hbd' : b ≠ d := hdistinct.ne (by decide : (1 : Fin 4) ≠ 3)
  have hca : c ≠ a := hdistinct.ne (by decide : (2 : Fin 4) ≠ 0)
  obtain ⟨t, ht, htb⟩ := hinc.side_ab
  obtain ⟨q, hq, hqc⟩ := hinc.side_bc
  obtain ⟨u, hu, hud⟩ := hinc.side_cd
  obtain ⟨v, hv, hva⟩ := hinc.side_da
  have hv' : inner.IsTangentAt v line[ℝ, a, d] := by
    rwa [AffineSubspace.affineSpan_pair_comm]
  have ht' : inner.IsTangentAt t line[ℝ, b, a] := by
    rwa [AffineSubspace.affineSpan_pair_comm]
  have hq' : inner.IsTangentAt q line[ℝ, c, b] := by
    rwa [AffineSubspace.affineSpan_pair_comm]
  have hnA := sphere_not_collinear_of_mem_distinct hb ha hd hba hbd' hda.symm
  have hnB := sphere_not_collinear_of_mem_distinct ha hb hc hba.symm hca.symm hbc
  have hnC := sphere_not_collinear_of_mem_distinct hb hc hd hbc hbd' hdc.symm
  have hr := hinc.radius_pos
  have hAp := contact_dist_pos hr hba hda hnA ht hv' htb hva.symm
  have hBp := contact_dist_pos hr hba.symm hbc.symm hnB ht' hq htb.symm hqc
  have hprod := cos_opposite_angles_sum_zero outer ha hb hc hd hba hda hbc hdc hbd' hac hbd
  rw [cos_vertex_angle_of_tangent_contacts hr hba hda hnA ht hv' htb hva.symm,
    cos_vertex_angle_of_tangent_contacts hr hbc hdc hnC hq' hu hqc.symm hud] at hprod
  have hprod' := product_eq_radius_sq_of_opposite_cos dist_nonneg dist_nonneg hr hprod
  obtain ⟨h, e⟩ := fuss_of_contact_coordinates ρ ha hb hc hba hbc.symm hnB hr ht hq htb hqc
    hAp hBp hprod'
  exact ⟨(sq_lt_sq₀ dist_nonneg (radius_nonneg_of_mem ha)).mp h, e⟩

/-- For a convex bicentric quadrilateral in a real Euclidean plane, with circumradius `R`,
inradius `r` and distance `x` between the centers, the sum of the inverse squares of `R - x`
and `R + x` is the inverse square of `r`. In particular `√2 * r ≤ R`. -/
theorem fuss_theorem {outer inner : Sphere P} {a b c d p : P}
    (hdistinct : Function.Injective ![a, b, c, d])
    (ha : a ∈ outer) (hb : b ∈ outer) (hc : c ∈ outer) (hd : d ∈ outer)
    (hac : Sbtw ℝ a p c) (hbd : Sbtw ℝ b p d)
    (hinc : inner.IsQuadrilateralIncircle a b c d) :
    let x := dist inner.center outer.center
    1 / (outer.radius - x) ^ 2 + 1 / (outer.radius + x) ^ 2 = 1 / inner.radius ^ 2 ∧
      Real.sqrt 2 * inner.radius ≤ outer.radius := by
  obtain ⟨h, e⟩ := fuss_center_dist_and_radius_identity hdistinct ha hb hc hd hac hbd hinc
  let x := dist inner.center outer.center
  let R := outer.radius
  let r := inner.radius
  have hx : 0 ≤ x := dist_nonneg
  have hRp : 0 < R := lt_of_le_of_lt hx h
  have hp : 0 < r := hinc.radius_pos
  have h₁ : R - x ≠ 0 := (sub_pos.mpr h).ne'
  have h₂ : R + x ≠ 0 := (add_pos_of_pos_of_nonneg hRp hx).ne'
  have h₃ : r ≠ 0 := hp.ne'
  change (R ^ 2 - x ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + x ^ 2) at e
  dsimp only
  constructor
  · change 1 / (R - x) ^ 2 + 1 / (R + x) ^ 2 = 1 / r ^ 2
    field_simp [h₁, h₂, h₃]
    linear_combination -e
  · change Real.sqrt 2 * r ≤ R
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hp.le) hRp.le).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hK : 0 ≤ R ^ 2 - x ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ hx hRp.le).mpr h.le)
    have hKl : R ^ 2 - x ^ 2 ≤ R ^ 2 := sub_le_self _ (sq_nonneg _)
    have hsq := (sq_le_sq₀ hK (sq_nonneg R)).mpr hKl
    have hR₂ : 0 < R ^ 2 := sq_pos_of_pos hRp
    apply (le_of_mul_le_mul_right · hR₂)
    calc
      (2 * r ^ 2) * R ^ 2 ≤ 2 * r ^ 2 * (R ^ 2 + x ^ 2) := by
        gcongr
        exact le_add_of_nonneg_right (sq_nonneg x)
      _ = (R ^ 2 - x ^ 2) ^ 2 := e.symm
      _ ≤ R ^ 2 * R ^ 2 := by simpa only [pow_two (R ^ 2)] using hsq

end EuclideanGeometry.Sphere
