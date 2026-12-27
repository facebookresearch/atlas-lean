/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.FussTheorem
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuss's theorem and its converse

This module completes the equivalence between the existence of a convex bicentric quadrilateral
inscribed in `outer` and circumscribed about `inner` (with positive inradius `r` and strictly
crossing diagonals) and the conditions `0 < r`, `x + r < R`, and Fuss's relation
`1 / (R - x)² + 1 / (R + x)² = 1 / r²`.

The forward direction reuses `fuss_center_dist_and_radius_identity` and `fuss_theorem` from
`MathlibExt.Geometry.Euclidean.FussTheorem`. The converse is proved here directly in the
orthonormal frame of a tangent side through the prescribed vertex `a ∈ outer`: writing
`α = √(dist a inner.center ^ 2 - r ^ 2)`, `β` for the remaining tangent segment on that chord,
and `γ = r² / α`, `δ = r² / β` for the opposite tangent lengths, the remaining
vertices `c, d`,
the four tangency points, and the diagonal intersection `p = (γ a + α c)/(α + γ) =
(δ b + β d)/(β + δ)` are given explicitly and verified algebraically.

## References

* [W. E. Byerly, *The In- and-Circumscribed Quadrilateral* (pp. 123–126)][byerly1909quadrilateral]
  (not read; unverified)
* [R. A. Johnson, *Modern Geometry* (§124, Corollary, p. 95;
  §125, pp. 95–96)][johnson1929modern] (not read; unverified)
-/

public section

open AffineSubspace EuclideanGeometry Module
open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace EuclideanGeometry.Sphere

section CoordinateConverse

private lemma fuss_y_symm {α β r y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hy : 4 * β * r * y =
      (β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2)) :
    4 * α * r * y =
      (α + r ^ 2 / β) * (α ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - α ^ 2) := by
  have hdiff : 4 * α * β * r * y -
      β * ((α + r ^ 2 / β) * (α ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - α ^ 2)) = 0 := by
    have h1 : α * (4 * β * r * y -
        ((β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2))) = 0 := by
      rw [hy, sub_self, mul_zero]
    field_simp [hα.ne', hβ.ne'] at h1 ⊢
    linarith
  have h2 : β * (4 * α * r * y -
      ((α + r ^ 2 / β) * (α ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - α ^ 2))) = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hβ.ne')

private lemma fuss_y_from_relation {α β r x y R xd : ℝ}
    (hα : 0 < α)
    (hx : 2 * x = β - α)
    (hR : (x + α) ^ 2 + y ^ 2 = R ^ 2)
    (hxd : x ^ 2 + (y - r) ^ 2 = xd ^ 2)
    (hrel : (R ^ 2 - xd ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + xd ^ 2)) :
    4 * β * r * y =
      (β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2) := by
  set K : ℝ := R ^ 2 - xd ^ 2
  have hKdef : K = α * β + 2 * r * y - r ^ 2 := by
    change R ^ 2 - xd ^ 2 = _
    rw [← hR, ← hxd]
    linear_combination α * hx
  have hR4 : 4 * R ^ 2 = (α + β) ^ 2 + 4 * y ^ 2 := by
    rw [← hR]
    linear_combination (2 * x + 3 * α + β) * hx
  have hquad : K ^ 2 = 2 * r ^ 2 * (2 * R ^ 2 - K) := by
    have : R ^ 2 + xd ^ 2 = 2 * R ^ 2 - K := by
      dsimp only [K]; ring
    rw [← this]
    exact hrel
  have hlin : 2 * α * β * K = (α ^ 2 + r ^ 2) * (β ^ 2 + r ^ 2) := by
    have h4 : 4 * K ^ 2 = 4 * r ^ 2 * (4 * R ^ 2) - 8 * r ^ 2 * K := by
      linear_combination 4 * hquad
    rw [hR4] at h4
    have h5 : 4 * K ^ 2 =
        4 * r ^ 2 * (α + β) ^ 2 + 4 * (2 * r * y) ^ 2 - 8 * r ^ 2 * K := by
      linear_combination h4
    have hyK : 2 * r * y = K + r ^ 2 - α * β := by linarith [hKdef]
    rw [hyK] at h5
    linear_combination h5 / 4
  have h4a : 4 * α * β * r * y =
      α * ((β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2)) := by
    have hstep : 4 * α * β * r * y = 2 * α * β * (K + r ^ 2 - α * β) := by
      linear_combination 2 * α * β * hKdef.symm
    rw [hstep, show 2 * α * β * (K + r ^ 2 - α * β) =
      2 * α * β * K + 2 * α * β * (r ^ 2 - α * β) by ring, hlin]
    field_simp [hα.ne']
    ring
  exact mul_left_cancel₀ hα.ne' (by linear_combination h4a)

private lemma fuss_coords_outer_c {α β r x y R : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (hx : 2 * x = β - α)
    (hy : 4 * β * r * y =
      (β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2))
    (hR : (x + α) ^ 2 + y ^ 2 = R ^ 2) :
    let γ := r ^ 2 / α
    let wx := (r ^ 2 - β ^ 2) / (β ^ 2 + r ^ 2)
    let wy := 2 * β * r / (β ^ 2 + r ^ 2)
    let cx := β + (β + γ) * wx
    let cy := (β + γ) * wy
    (cx - x) ^ 2 + (cy - y) ^ 2 = R ^ 2 := by
  dsimp only
  have hden : β ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hx' : x = (β - α) / 2 := by linarith
  have hy' : y =
      ((β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2)) / (4 * β * r) := by
    rw [eq_div_iff (by positivity : 4 * β * r ≠ 0)]
    linarith [hy]
  rw [← hR, hx', hy']
  field_simp [hα.ne', hβ.ne', hr.ne', hden]
  ring

private lemma fuss_coords_outer_d {α β r x y R : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (hx : 2 * x = β - α)
    (hy : 4 * α * r * y =
      (α + r ^ 2 / β) * (α ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - α ^ 2))
    (hR : (x + α) ^ 2 + y ^ 2 = R ^ 2) :
    let δ := r ^ 2 / β
    let wx := -(r ^ 2 - α ^ 2) / (α ^ 2 + r ^ 2)
    let wy := 2 * α * r / (α ^ 2 + r ^ 2)
    let dx := -α + (α + δ) * wx
    let dy := (α + δ) * wy
    (dx - x) ^ 2 + (dy - y) ^ 2 = R ^ 2 := by
  dsimp only
  have hden : α ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hx' : x = (β - α) / 2 := by linarith
  have hy' : y =
      ((α + r ^ 2 / β) * (α ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - α ^ 2)) / (4 * α * r) := by
    rw [eq_div_iff (by positivity : 4 * α * r ≠ 0)]
    linarith [hy]
  rw [← hR, hx', hy']
  field_simp [hα.ne', hβ.ne', hr.ne', hden]
  ring

private lemma fuss_coords_side_cd {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) :
    let γ := r ^ 2 / α
    let δ := r ^ 2 / β
    let cx := β + (β + γ) * ((r ^ 2 - β ^ 2) / (β ^ 2 + r ^ 2))
    let cy := (β + γ) * (2 * β * r / (β ^ 2 + r ^ 2))
    let dx := -α + (α + δ) * (-(r ^ 2 - α ^ 2) / (α ^ 2 + r ^ 2))
    let dy := (α + δ) * (2 * α * r / (α ^ 2 + r ^ 2))
    let t3x := (δ * cx + γ * dx) / (γ + δ)
    let t3y := (δ * cy + γ * dy) / (γ + δ)
    (dx - cx) ^ 2 + (dy - cy) ^ 2 = (γ + δ) ^ 2 ∧
      t3x ^ 2 + (t3y - r) ^ 2 = r ^ 2 ∧
      (dx - cx) * t3x + (dy - cy) * (t3y - r) = 0 := by
  dsimp only
  have hda : α ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hdb : β ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hgd : r ^ 2 / α + r ^ 2 / β ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hα.ne', hβ.ne', hr.ne', hda, hdb, hgd]; ring)

private lemma fuss_coords_side_bc {α β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    let γ := r ^ 2 / α
    let wbx := (r ^ 2 - β ^ 2) / (β ^ 2 + r ^ 2)
    let wby := 2 * β * r / (β ^ 2 + r ^ 2)
    let cx := β + (β + γ) * wbx
    let cy := (β + γ) * wby
    let t2x := β + β * wbx
    let t2y := β * wby
    t2x ^ 2 + (t2y - r) ^ 2 = r ^ 2 ∧
      (cx - β) * t2x + cy * (t2y - r) = 0 := by
  dsimp only
  have hdb : β ^ 2 + r ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩ <;> (field_simp [hβ.ne', hr.ne', hdb]; ring)

private lemma fuss_coords_side_da {α β r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    let δ := r ^ 2 / β
    let wax := -(r ^ 2 - α ^ 2) / (α ^ 2 + r ^ 2)
    let way := 2 * α * r / (α ^ 2 + r ^ 2)
    let dx := -α + (α + δ) * wax
    let dy := (α + δ) * way
    let t4x := -α + α * wax
    let t4y := α * way
    t4x ^ 2 + (t4y - r) ^ 2 = r ^ 2 ∧
      (-α - dx) * t4x + (0 - dy) * (t4y - r) = 0 := by
  dsimp only
  have hda : α ^ 2 + r ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩ <;> (field_simp [hα.ne', hr.ne', hda]; ring)

private lemma fuss_coords_diag_cross {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) :
    let γ := r ^ 2 / α
    let δ := r ^ 2 / β
    let cx := β + (β + γ) * ((r ^ 2 - β ^ 2) / (β ^ 2 + r ^ 2))
    let cy := (β + γ) * (2 * β * r / (β ^ 2 + r ^ 2))
    let dx := -α + (α + δ) * (-(r ^ 2 - α ^ 2) / (α ^ 2 + r ^ 2))
    let dy := (α + δ) * (2 * α * r / (α ^ 2 + r ^ 2))
    (γ * (-α) + α * cx) / (α + γ) = (δ * β + β * dx) / (β + δ) ∧
      (γ * 0 + α * cy) / (α + γ) = (δ * 0 + β * dy) / (β + δ) := by
  dsimp only
  have hda : α ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hdb : β ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hag : α + r ^ 2 / α ≠ 0 := by positivity
  have hbd : β + r ^ 2 / β ≠ 0 := by positivity
  refine ⟨?_, ?_⟩ <;> (field_simp [hα.ne', hβ.ne', hr.ne', hda, hdb, hag, hbd]; ring)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma isTangentAt_of_frame {s : Sphere P} {a b t : P}
    (ht : t ∈ s) (hseg : Wbtw ℝ a t b)
    (hperp : ⟪(b -ᵥ a : V), (t -ᵥ s.center : V)⟫ = 0) :
    s.IsTangentAt t line[ℝ, a, b] := by
  obtain ⟨z, hz, rfl⟩ := hseg
  refine ⟨ht, AffineMap.lineMap_mem z (left_mem_affineSpan_pair ℝ a b)
    (right_mem_affineSpan_pair ℝ a b), ?_⟩
  intro q hq
  obtain ⟨w, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [mem_orthRadius_iff_inner_left]
  have hh : (AffineMap.lineMap a b w -ᵥ AffineMap.lineMap a b z : V) =
      (w - z) • (b -ᵥ a : V) := by
    simp only [AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right, sub_smul]
  rw [hh, real_inner_smul_left, hperp, mul_zero]

private lemma norm_sq_frame [Fact (Module.finrank ℝ V = 2)] (ρ : Orientation ℝ V (Fin 2))
    {u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : ⟪u, n⟫ = 0) (v : V) :
    ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + ⟪n, v⟫ ^ 2 := by
  have h₁ := ρ.inner_sq_add_areaForm_sq u n
  rw [h, zero_pow two_ne_zero, zero_add, hu, hn, one_pow, one_mul] at h₁
  have h₂ := ρ.inner_sq_add_areaForm_sq u v
  rw [hu, one_pow, one_mul] at h₂
  have h₃ := ρ.inner_mul_inner_add_areaForm_mul_areaForm u n v
  rw [h, zero_mul, zero_add, hu, one_pow, one_mul] at h₃
  rw [h₃.symm, mul_pow, h₁, one_mul]
  exact h₂.symm

private lemma frame_decomp [Fact (Module.finrank ℝ V = 2)] (ρ : Orientation ℝ V (Fin 2))
    {u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : ⟪u, n⟫ = 0) (v : V) :
    ⟪u, v⟫ • u + ⟪n, v⟫ • n = v := by
  have h₁ := ρ.inner_sq_add_areaForm_sq u n
  rw [h, zero_pow two_ne_zero, zero_add, hu, hn, one_pow, one_mul] at h₁
  apply ext_inner_right ℝ
  intro z
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h₂ := ρ.inner_mul_inner_add_areaForm_mul_areaForm u n v
  have h₃ := ρ.inner_mul_inner_add_areaForm_mul_areaForm u n z
  have h₄ := ρ.inner_mul_inner_add_areaForm_mul_areaForm u v z
  rw [h, zero_mul, zero_add, hu, one_pow, one_mul] at h₂ h₃
  rw [hu, one_pow, one_mul] at h₄
  rw [h₂.symm, h₃.symm]
  linear_combination h₄ + (ρ.areaForm u v * ρ.areaForm u z) * h₁

private lemma fuss_coords_side_segs {α β γ δ wbx wby wax way : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    let za : ℝ × ℝ := (-α, 0)
    let zb : ℝ × ℝ := (β, 0)
    let zc : ℝ × ℝ := (β + (β + γ) * wbx, (β + γ) * wby)
    let zd : ℝ × ℝ := (-α + (α + δ) * wax, (α + δ) * way)
    let zt1 : ℝ × ℝ := (0, 0)
    let zt2 : ℝ × ℝ := (β + β * wbx, β * wby)
    let zt3 : ℝ × ℝ :=
      ((δ * zc.1 + γ * zd.1) / (γ + δ), (δ * zc.2 + γ * zd.2) / (γ + δ))
    let zt4 : ℝ × ℝ := (-α + α * wax, α * way)
    ((1 - α / (α + β)) * za.1 + (α / (α + β)) * zb.1 = zt1.1 ∧
      (1 - α / (α + β)) * za.2 + (α / (α + β)) * zb.2 = zt1.2) ∧
    ((1 - β / (β + γ)) * zb.1 + (β / (β + γ)) * zc.1 = zt2.1 ∧
      (1 - β / (β + γ)) * zb.2 + (β / (β + γ)) * zc.2 = zt2.2) ∧
    ((1 - γ / (γ + δ)) * zc.1 + (γ / (γ + δ)) * zd.1 = zt3.1 ∧
      (1 - γ / (γ + δ)) * zc.2 + (γ / (γ + δ)) * zd.2 = zt3.2) ∧
    ((1 - δ / (α + δ)) * zd.1 + (δ / (α + δ)) * za.1 = zt4.1 ∧
      (1 - δ / (α + δ)) * zd.2 + (δ / (α + δ)) * za.2 = zt4.2) := by
  have h1 : α + β ≠ 0 := (add_pos hα hβ).ne'
  have h2 : β + γ ≠ 0 := (add_pos hβ hγ).ne'
  have h3 : γ + δ ≠ 0 := (add_pos hγ hδ).ne'
  have h4 : α + δ ≠ 0 := (add_pos hα hδ).ne'
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp [h1]; ring
  · field_simp [h1]; ring
  · field_simp [h2]; ring
  · field_simp [h2]; ring
  · field_simp [h3]; ring
  · field_simp [h3]; ring
  · field_simp [h4]; ring
  · field_simp [h4]; ring

private lemma fuss_converse_from_frame [Fact (Module.finrank ℝ V = 2)]
    (ρ : Orientation ℝ V (Fin 2)) {outer inner : Sphere P} {a t₁ : P} {u n : V}
    {α β r x y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hR_nn : 0 ≤ outer.radius)
    (hir : inner.radius = r)
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (ha_eq : ((-α) • u + (0 : ℝ) • n) +ᵥ t₁ = a)
    (hI_eq : ((0 : ℝ) • u + r • n) +ᵥ t₁ = inner.center)
    (hO_eq : (x • u + y • n) +ᵥ t₁ = outer.center)
    (hR_eq : (x + α) ^ 2 + y ^ 2 = outer.radius ^ 2)
    (hx_eq : 2 * x = β - α)
    (hy_bc : 4 * β * r * y =
      (β + r ^ 2 / α) * (β ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - β ^ 2)) :
    ∃ b c d p : P, Function.Injective ![a, b, c, d] ∧
      b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
      inner.IsQuadrilateralIncircle a b c d := by
  have hu_self : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hn_self : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hnu : ⟪n, u⟫ = 0 := by rw [real_inner_comm, hun]
  let pt : ℝ × ℝ → P := fun z => (z.1 • u + z.2 • n) +ᵥ t₁
  have hdist_sq : ∀ (X₁ Y₁ X₂ Y₂ : ℝ),
      dist (pt (X₁, Y₁)) (pt (X₂, Y₂)) ^ 2 = (X₁ - X₂) ^ 2 + (Y₁ - Y₂) ^ 2 := by
    intro X₁ Y₁ X₂ Y₂
    dsimp only [pt]
    rw [dist_eq_norm_vsub V, vadd_vsub_vadd_cancel_right]
    rw [show (X₁ • u + Y₁ • n) - (X₂ • u + Y₂ • n) =
      (X₁ - X₂) • u + (Y₁ - Y₂) • n by rw [sub_smul, sub_smul]; abel]
    rw [norm_sq_frame ρ hu hn hun]
    simp only [inner_add_right, real_inner_smul_right, hu_self, hn_self, hun, hnu,
      mul_one, mul_zero, add_zero, zero_add]
  have hpt_inj : Function.Injective pt := by
    intro z₁ z₂ h
    have hd : dist (pt z₁) (pt z₂) ^ 2 = 0 := by simp [h]
    rw [hdist_sq] at hd
    ext <;> nlinarith [sq_nonneg (z₁.1 - z₂.1), sq_nonneg (z₁.2 - z₂.2)]
  have hpt_lineMap : ∀ z₁ z₂ : ℝ × ℝ, ∀ s : ℝ,
      AffineMap.lineMap (pt z₁) (pt z₂) s =
        pt ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2) := by
    intro z₁ z₂ s
    dsimp only [pt]
    rw [AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right, vadd_vadd]
    congr 1
    rw [show (1 - s) * z₁.1 + s * z₂.1 = s * (z₂.1 - z₁.1) + z₁.1 by ring,
      show (1 - s) * z₁.2 + s * z₂.2 = s * (z₂.2 - z₁.2) + z₁.2 by ring,
      add_smul, add_smul, smul_sub, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul,
      mul_sub, mul_sub, sub_smul, sub_smul]
    abel
  have hpt_wbtw : ∀ z₁ zm z₂ : ℝ × ℝ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (1 - s) * z₁.1 + s * z₂.1 = zm.1 → (1 - s) * z₁.2 + s * z₂.2 = zm.2 →
      Wbtw ℝ (pt z₁) (pt zm) (pt z₂) := by
    intro z₁ zm z₂ s hs0 hs1 h1 h2
    exact ⟨s, ⟨hs0, hs1⟩, by rw [hpt_lineMap, h1, h2]⟩
  have hpt_perp : ∀ z₁ z₂ z₃ z₄ : ℝ × ℝ,
      (z₂.1 - z₁.1) * (z₄.1 - z₃.1) + (z₂.2 - z₁.2) * (z₄.2 - z₃.2) = 0 →
      ⟪(pt z₂ -ᵥ pt z₁ : V), (pt z₄ -ᵥ pt z₃ : V)⟫ = 0 := by
    intro z₁ z₂ z₃ z₄ h0
    dsimp only [pt]
    rw [vadd_vsub_vadd_cancel_right, vadd_vsub_vadd_cancel_right]
    rw [show (z₂.1 • u + z₂.2 • n) - (z₁.1 • u + z₁.2 • n) =
        (z₂.1 - z₁.1) • u + (z₂.2 - z₁.2) • n by rw [sub_smul, sub_smul]; abel,
      show (z₄.1 • u + z₄.2 • n) - (z₃.1 • u + z₃.2 • n) =
        (z₄.1 - z₃.1) • u + (z₄.2 - z₃.2) • n by rw [sub_smul, sub_smul]; abel]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu_self, hn_self, hun, hnu, mul_one, mul_zero, add_zero, zero_add]
    linarith
  set R : ℝ := outer.radius
  set γ : ℝ := r ^ 2 / α
  set δ : ℝ := r ^ 2 / β
  have hγ : 0 < γ := by positivity
  have hδ : 0 < δ := by positivity
  have hy_ad : 4 * α * r * y =
      (α + δ) * (α ^ 2 + r ^ 2) + (α + β) * (r ^ 2 - α ^ 2) :=
    fuss_y_symm hα hβ hy_bc
  let wbx : ℝ := (r ^ 2 - β ^ 2) / (β ^ 2 + r ^ 2)
  let wby : ℝ := 2 * β * r / (β ^ 2 + r ^ 2)
  let wax : ℝ := -(r ^ 2 - α ^ 2) / (α ^ 2 + r ^ 2)
  let way : ℝ := 2 * α * r / (α ^ 2 + r ^ 2)
  let za : ℝ × ℝ := (-α, 0)
  let zb : ℝ × ℝ := (β, 0)
  let zc : ℝ × ℝ := (β + (β + γ) * wbx, (β + γ) * wby)
  let zd : ℝ × ℝ := (-α + (α + δ) * wax, (α + δ) * way)
  let zt1 : ℝ × ℝ := (0, 0)
  let zt2 : ℝ × ℝ := (β + β * wbx, β * wby)
  let zt3 : ℝ × ℝ := ((δ * zc.1 + γ * zd.1) / (γ + δ), (δ * zc.2 + γ * zd.2) / (γ + δ))
  let zt4 : ℝ × ℝ := (-α + α * wax, α * way)
  let zp : ℝ × ℝ := ((γ * za.1 + α * zc.1) / (α + γ), (γ * za.2 + α * zc.2) / (α + γ))
  have hcd_all := fuss_coords_side_cd hα hβ hr
  have hdiag_all := fuss_coords_diag_cross hα hβ hr
  have hmem_outer : ∀ z : ℝ × ℝ,
      (z.1 - x) ^ 2 + (z.2 - y) ^ 2 = R ^ 2 → pt z ∈ outer := by
    intro z hz
    rw [mem_sphere, ← hO_eq]
    have hsq : dist (pt z) (pt (x, y)) ^ 2 = R ^ 2 :=
      (hdist_sq z.1 z.2 x y).trans hz
    exact (sq_eq_sq₀ dist_nonneg hR_nn).mp hsq
  have hmem_inner : ∀ z : ℝ × ℝ, z.1 ^ 2 + (z.2 - r) ^ 2 = r ^ 2 → pt z ∈ inner := by
    intro z hz
    rw [mem_sphere, ← hI_eq, hir]
    have hsq : dist (pt z) (pt (0, r)) ^ 2 = r ^ 2 := by
      have h1 := hdist_sq z.1 z.2 0 r
      rw [sub_zero] at h1
      exact h1.trans hz
    exact (sq_eq_sq₀ dist_nonneg hr.le).mp hsq
  have hb_out : pt zb ∈ outer :=
    hmem_outer zb (by
      dsimp only [zb]
      rw [show β - x = x + α by linarith, zero_sub, neg_sq]
      exact hR_eq)
  have hc_out : pt zc ∈ outer :=
    hmem_outer zc (fuss_coords_outer_c hα hβ hr hx_eq hy_bc hR_eq)
  have hd_out : pt zd ∈ outer :=
    hmem_outer zd (fuss_coords_outer_d hα hβ hr hx_eq hy_ad hR_eq)
  have hcy_pos : 0 < zc.2 := by dsimp only [zc, wby]; positivity
  have hdy_pos : 0 < zd.2 := by dsimp only [zd, way]; positivity
  have hcd_ne : zc ≠ zd := by
    intro he
    have hd0 : (zd.1 - zc.1) ^ 2 + (zd.2 - zc.2) ^ 2 = 0 := by simp [he]
    have : (γ + δ) ^ 2 = 0 := hcd_all.1.symm.trans hd0
    have hpos : 0 < (γ + δ) ^ 2 := by positivity
    linarith
  have hz_inj : Function.Injective ![za, zb, zc, zd] := by
    intro i j hij
    have h01 : za ≠ zb := fun h => by
      have := congrArg Prod.fst h; dsimp only [za, zb] at this; linarith
    have h02 : za ≠ zc := fun h => by
      have := congrArg Prod.snd h; dsimp only [za] at this; linarith
    have h03 : za ≠ zd := fun h => by
      have := congrArg Prod.snd h; dsimp only [za] at this; linarith
    have h12 : zb ≠ zc := fun h => by
      have := congrArg Prod.snd h; dsimp only [zb] at this; linarith
    have h13 : zb ≠ zd := fun h => by
      have := congrArg Prod.snd h; dsimp only [zb] at this; linarith
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij h03
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij h13
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
    · exact absurd hij hcd_ne
    · exact absurd hij.symm h03
    · exact absurd hij.symm h13
    · exact absurd hij.symm hcd_ne
    · rfl
  have hinj : Function.Injective ![a, pt zb, pt zc, pt zd] := by
    have heq : ![a, pt zb, pt zc, pt zd] = pt ∘ ![za, zb, zc, zd] := by
      funext i
      fin_cases i
      · exact ha_eq.symm
      · rfl
      · rfl
      · rfl
    rw [heq]
    exact hpt_inj.comp hz_inj
  have hpac : Sbtw ℝ a (pt zp) (pt zc) := by
    rw [show a = pt za from ha_eq.symm]
    have hag : 0 < α + γ := add_pos hα hγ
    have hseg : Wbtw ℝ (pt za) (pt zp) (pt zc) :=
      hpt_wbtw za zp zc (α / (α + γ)) (div_nonneg hα.le hag.le)
        ((div_le_one hag).mpr (by linarith))
        (by dsimp only [zp]; field_simp [hag.ne']; ring)
        (by dsimp only [zp]; field_simp [hag.ne']; ring)
    refine ⟨hseg, ?_, ?_⟩
    · intro h
      have hz := congrArg Prod.snd (hpt_inj h)
      have hzp_pos : 0 < zp.2 := by dsimp only [zp, za]; positivity
      linarith
    · intro h
      have hz := congrArg Prod.snd (hpt_inj h)
      dsimp only [zp, za] at hz
      have hfrac : (γ * 0 + α * zc.2) / (α + γ) < zc.2 := by
        rw [div_lt_iff₀ hag]; nlinarith
      linarith
  have hpbd : Sbtw ℝ (pt zb) (pt zp) (pt zd) := by
    have hbd : 0 < β + δ := add_pos hβ hδ
    have hd1 : (γ * (-α) + α * zc.1) / (α + γ) = (δ * β + β * zd.1) / (β + δ) :=
      hdiag_all.1
    have hd2 : (γ * 0 + α * zc.2) / (α + γ) = (δ * 0 + β * zd.2) / (β + δ) :=
      hdiag_all.2
    have hseg : Wbtw ℝ (pt zb) (pt zp) (pt zd) :=
      hpt_wbtw zb zp zd (β / (β + δ)) (div_nonneg hβ.le hbd.le)
        ((div_le_one hbd).mpr (by linarith))
        (by dsimp only [zp, za, zb, zd]; rw [hd1]; field_simp [hbd.ne']; ring)
        (by dsimp only [zp, za, zb, zd]; rw [hd2]; field_simp [hbd.ne']; ring)
    refine ⟨hseg, ?_, ?_⟩
    · intro h
      have hz := congrArg Prod.snd (hpt_inj h)
      have hzp_pos : 0 < zp.2 := by dsimp only [zp, za]; positivity
      linarith
    · intro h
      have hz := congrArg Prod.snd (hpt_inj h)
      have hzp_eq : zp.2 = (δ * zb.2 + β * zd.2) / (β + δ) := hd2
      rw [hzp_eq] at hz
      dsimp only [zb] at hz
      have hfrac : (δ * 0 + β * zd.2) / (β + δ) < zd.2 := by
        rw [div_lt_iff₀ hbd]; nlinarith
      linarith
  have hsegs := fuss_coords_side_segs (wbx := wbx) (wby := wby) (wax := wax) (way := way)
    hα hβ hγ hδ
  have hside_ab : ∃ q, inner.IsTangentAt q line[ℝ, a, pt zb] ∧ Wbtw ℝ a q (pt zb) := by
    have hαβ : 0 < α + β := add_pos hα hβ
    have hseg : Wbtw ℝ (pt za) (pt zt1) (pt zb) :=
      hpt_wbtw za zt1 zb (α / (α + β)) (div_nonneg hα.le hαβ.le)
        ((div_le_one hαβ).mpr (by linarith)) hsegs.1.1 hsegs.1.2
    refine ⟨pt zt1, ?_, by rwa [show a = pt za from ha_eq.symm]⟩
    rw [show a = pt za from ha_eq.symm]
    refine isTangentAt_of_frame (hmem_inner zt1 (by dsimp only [zt1]; ring)) hseg ?_
    rw [← hI_eq]
    exact hpt_perp za zb (0, r) zt1 (by dsimp only [za, zb, zt1]; ring)
  have hside_bc : ∃ q,
      inner.IsTangentAt q line[ℝ, pt zb, pt zc] ∧ Wbtw ℝ (pt zb) q (pt zc) := by
    have hβγ : 0 < β + γ := add_pos hβ hγ
    have hseg : Wbtw ℝ (pt zb) (pt zt2) (pt zc) :=
      hpt_wbtw zb zt2 zc (β / (β + γ)) (div_nonneg hβ.le hβγ.le)
        ((div_le_one hβγ).mpr (by linarith)) hsegs.2.1.1 hsegs.2.1.2
    have hbc := fuss_coords_side_bc (α := α) hβ hr
    refine ⟨pt zt2, isTangentAt_of_frame (hmem_inner zt2 hbc.1) hseg ?_, hseg⟩
    rw [← hI_eq]
    refine hpt_perp zb zc (0, r) zt2 ?_
    have h := hbc.2
    dsimp only [zb, zc, zt2, wbx, wby, γ] at h ⊢
    rw [sub_zero, sub_zero]; exact h
  have hside_cd : ∃ q,
      inner.IsTangentAt q line[ℝ, pt zc, pt zd] ∧ Wbtw ℝ (pt zc) q (pt zd) := by
    have hgd : 0 < γ + δ := add_pos hγ hδ
    have hseg : Wbtw ℝ (pt zc) (pt zt3) (pt zd) :=
      hpt_wbtw zc zt3 zd (γ / (γ + δ)) (div_nonneg hγ.le hgd.le)
        ((div_le_one hgd).mpr (by linarith)) hsegs.2.2.1.1 hsegs.2.2.1.2
    have ht3_in : zt3.1 ^ 2 + (zt3.2 - r) ^ 2 = r ^ 2 := by
      have h := hcd_all.2.1
      dsimp only [zt3, zc, zd, wbx, wby, wax, way, γ, δ] at h ⊢
      exact h
    refine ⟨pt zt3, isTangentAt_of_frame (hmem_inner zt3 ht3_in) hseg ?_, hseg⟩
    rw [← hI_eq]
    refine hpt_perp zc zd (0, r) zt3 ?_
    have h := hcd_all.2.2
    dsimp only [zt3, zc, zd, wbx, wby, wax, way, γ, δ] at h ⊢
    rw [sub_zero]; exact h
  have hside_da : ∃ q, inner.IsTangentAt q line[ℝ, pt zd, a] ∧ Wbtw ℝ (pt zd) q a := by
    have hαδ : 0 < α + δ := add_pos hα hδ
    have hseg : Wbtw ℝ (pt zd) (pt zt4) a := by
      rw [show a = pt za from ha_eq.symm]
      exact hpt_wbtw zd zt4 za (δ / (α + δ)) (div_nonneg hδ.le hαδ.le)
        ((div_le_one hαδ).mpr (by linarith)) hsegs.2.2.2.1 hsegs.2.2.2.2
    have hda := fuss_coords_side_da (β := β) hα hr
    refine ⟨pt zt4, isTangentAt_of_frame (hmem_inner zt4 hda.1) hseg ?_, hseg⟩
    rw [show a = pt za from ha_eq.symm, ← hI_eq]
    refine hpt_perp zd za (0, r) zt4 ?_
    have h := hda.2
    dsimp only [za, zd, zt4, wax, way, δ] at h ⊢
    rw [sub_zero]; exact h
  exact ⟨pt zb, pt zc, pt zd, pt zp, hinj, hb_out, hc_out, hd_out, hpac, hpbd,
    ⟨hir ▸ hr, hside_ab, hside_bc, hside_cd, hside_da⟩⟩

private lemma fuss_converse_vertex [Fact (Module.finrank ℝ V = 2)]
    {outer inner : Sphere P} (hr : 0 < inner.radius)
    (hinc : dist inner.center outer.center + inner.radius < outer.radius)
    (hrel : 1 / (outer.radius - dist inner.center outer.center) ^ 2 +
        1 / (outer.radius + dist inner.center outer.center) ^ 2 = 1 / inner.radius ^ 2)
    {a : P} (ha : a ∈ outer) :
    ∃ b c d p : P, Function.Injective ![a, b, c, d] ∧
      b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
      inner.IsQuadrilateralIncircle a b c d := by
  have hxd_nn : 0 ≤ dist inner.center outer.center := dist_nonneg
  have hRp : 0 < outer.radius := lt_of_le_of_lt (add_nonneg hxd_nn hr.le) hinc
  have hRsub : 0 < outer.radius - dist inner.center outer.center := by linarith
  have hRadd : 0 < outer.radius + dist inner.center outer.center := by linarith
  have hrel_alg : (outer.radius ^ 2 - dist inner.center outer.center ^ 2) ^ 2 =
      2 * inner.radius ^ 2 * (outer.radius ^ 2 + dist inner.center outer.center ^ 2) := by
    field_simp [hRsub.ne', hRadd.ne', hr.ne'] at hrel
    linear_combination -hrel
  have hdAI_gt : inner.radius < dist a inner.center := by
    have htri := dist_triangle a inner.center outer.center
    rw [mem_sphere.mp ha] at htri
    linarith
  have hdAI_pos : 0 < dist a inner.center := lt_trans hr hdAI_gt
  set α : ℝ := Real.sqrt (dist a inner.center ^ 2 - inner.radius ^ 2)
  have hα_sq : α ^ 2 = dist a inner.center ^ 2 - inner.radius ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith))
  have hα : 0 < α := Real.sqrt_pos.mpr (by nlinarith)
  have hdim : Module.finrank ℝ V = 2 := Fact.out
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hdim
  let ρ : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hdim).orientation
  let e : V := NormedSpace.normalize (inner.center -ᵥ a : V)
  let ep : V := ρ.rightAngleRotation e
  have he_norm : ‖e‖ = 1 :=
    NormedSpace.norm_normalize (vsub_ne_zero.mpr fun h => by
      rw [h, dist_self] at hdAI_pos; exact lt_irrefl 0 hdAI_pos)
  have hep_norm : ‖ep‖ = 1 := by simp [ep, he_norm]
  have he_self : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hep_self : ⟪ep, ep⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hep_norm, one_pow]
  have he_orth : ⟪e, ep⟫ = 0 := by simp [ep]
  have hep_orth : ⟪ep, e⟫ = 0 := by rw [real_inner_comm, he_orth]
  let dAI : ℝ := dist a inner.center
  let u : V := (α / dAI) • e - (inner.radius / dAI) • ep
  let n : V := (inner.radius / dAI) • e + (α / dAI) • ep
  have hcs : (α / dAI) ^ 2 + (inner.radius / dAI) ^ 2 = 1 := by
    dsimp only [dAI]
    field_simp [hdAI_pos.ne']
    linarith [hα_sq]
  have hu_self : ⟪u, u⟫ = 1 := by
    simp only [u, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      he_self, hep_self, he_orth, hep_orth, mul_zero, mul_one, sub_zero, zero_sub]
    linear_combination hcs
  have hn_self : ⟪n, n⟫ = 1 := by
    simp only [n, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he_self, hep_self, he_orth, hep_orth, mul_zero, mul_one, add_zero, zero_add]
    linear_combination hcs
  have hu : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu_self]
    nlinarith [norm_nonneg u]
  have hn : ‖n‖ = 1 := by
    have : ‖n‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hn_self]
    nlinarith [norm_nonneg n]
  have hun : ⟪u, n⟫ = 0 := by
    simp only [u, n, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he_self, hep_self, he_orth, hep_orth, mul_zero, mul_one, sub_zero]
    ring
  have hnu : ⟪n, u⟫ = 0 := by rw [real_inner_comm, hun]
  have hIa : (inner.center -ᵥ a : V) = α • u + inner.radius • n := by
    have h1 : (inner.center -ᵥ a : V) = dAI • e := by
      have : dAI = ‖(inner.center -ᵥ a : V)‖ :=
        (dist_comm a inner.center).trans (dist_eq_norm_vsub V inner.center a)
      rw [this]
      exact (NormedSpace.norm_smul_normalize _).symm
    rw [h1]
    have hce : α * (α / dAI) + inner.radius * (inner.radius / dAI) = dAI := by
      dsimp only [dAI]; field_simp [hdAI_pos.ne']; linarith [hα_sq]
    have hcp : -(α * (inner.radius / dAI)) + inner.radius * (α / dAI) = 0 := by ring
    dsimp only [u, n]
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc dAI • e
        = (α * (α / dAI) + inner.radius * (inner.radius / dAI)) • e +
            (-(α * (inner.radius / dAI)) + inner.radius * (α / dAI)) • ep := by
          rw [hce, hcp, zero_smul, add_zero]
      _ = (α * (α / dAI)) • e - (α * (inner.radius / dAI)) • ep +
            ((inner.radius * (inner.radius / dAI)) • e + (inner.radius * (α / dAI)) • ep) := by
          rw [add_smul, add_smul, neg_smul]; abel
  let t₁ : P := α • u +ᵥ a
  have ha_eq : ((-α) • u + (0 : ℝ) • n) +ᵥ t₁ = a := by
    simp only [zero_smul, add_zero, t₁, vadd_vadd, neg_smul, neg_add_cancel, zero_vadd]
  have hI_eq : ((0 : ℝ) • u + inner.radius • n) +ᵥ t₁ = inner.center := by
    simp only [zero_smul, zero_add, t₁, vadd_vadd]
    have : inner.radius • n + α • u = inner.center -ᵥ a := by rw [add_comm, hIa]
    rw [this, vsub_vadd]
  let x : ℝ := ⟪u, outer.center -ᵥ t₁⟫
  let y : ℝ := ⟪n, outer.center -ᵥ t₁⟫
  have hO_eq : (x • u + y • n) +ᵥ t₁ = outer.center := by
    rw [frame_decomp ρ hu hn hun (outer.center -ᵥ t₁), vsub_vadd]
  have hsq_at : ∀ (X₁ Y₁ X₂ Y₂ : ℝ),
      dist ((X₁ • u + Y₁ • n) +ᵥ t₁ : P) ((X₂ • u + Y₂ • n) +ᵥ t₁ : P) ^ 2 =
        (X₁ - X₂) ^ 2 + (Y₁ - Y₂) ^ 2 := by
    intro X₁ Y₁ X₂ Y₂
    rw [dist_eq_norm_vsub V, vadd_vsub_vadd_cancel_right]
    rw [show (X₁ • u + Y₁ • n) - (X₂ • u + Y₂ • n) =
      (X₁ - X₂) • u + (Y₁ - Y₂) • n by rw [sub_smul, sub_smul]; abel]
    rw [norm_sq_frame ρ hu hn hun]
    simp only [inner_add_right, real_inner_smul_right, hu_self, hn_self, hun, hnu,
      mul_one, mul_zero, add_zero, zero_add]
  have hR_eq : (x + α) ^ 2 + y ^ 2 = outer.radius ^ 2 := by
    have h1 := hsq_at (-α) 0 x y
    rw [ha_eq, hO_eq, mem_sphere.mp ha] at h1
    linarith
  have hxd_eq : x ^ 2 + (y - inner.radius) ^ 2 = dist inner.center outer.center ^ 2 := by
    have h1 := hsq_at x y 0 inner.radius
    rw [hO_eq, hI_eq, dist_comm outer.center inner.center] at h1
    linarith
  have ht1I : dist t₁ inner.center = inner.radius := by
    have h1 := hsq_at 0 0 0 inner.radius
    have hz : ((0 : ℝ) • u + (0 : ℝ) • n) +ᵥ t₁ = t₁ := by simp
    rw [hz, hI_eq] at h1
    have h2 : dist t₁ inner.center ^ 2 = inner.radius ^ 2 := by linarith
    exact (sq_eq_sq₀ dist_nonneg hr.le).mp h2
  have ht1O : dist t₁ outer.center < outer.radius := by
    linarith [dist_triangle t₁ inner.center outer.center]
  have hxy : x ^ 2 + y ^ 2 < outer.radius ^ 2 := by
    have h1 := hsq_at 0 0 x y
    have hz : ((0 : ℝ) • u + (0 : ℝ) • n) +ᵥ t₁ = t₁ := by simp
    rw [hz, hO_eq] at h1
    have h2 : dist t₁ outer.center ^ 2 < outer.radius ^ 2 :=
      (sq_lt_sq₀ dist_nonneg hRp.le).mpr ht1O
    linarith
  let β : ℝ := α + 2 * x
  have hβ : 0 < β := by
    have hαβ : α * β = outer.radius ^ 2 - (x ^ 2 + y ^ 2) := by
      dsimp only [β]; linarith [hR_eq]
    have hpos : 0 < α * β := by linarith
    exact (mul_pos_iff_of_pos_left hα).mp hpos
  have hx_eq : 2 * x = β - α := by dsimp only [β]; ring
  have hy_bc : 4 * β * inner.radius * y =
      (β + inner.radius ^ 2 / α) * (β ^ 2 + inner.radius ^ 2) +
        (α + β) * (inner.radius ^ 2 - β ^ 2) :=
    fuss_y_from_relation hα hx_eq hR_eq hxd_eq hrel_alg
  exact fuss_converse_from_frame ρ hα hβ hr hRp.le rfl hu hn hun
    ha_eq hI_eq hO_eq hR_eq hx_eq hy_bc

end CoordinateConverse

/-- **Fuss's theorem and its converse.** In a real Euclidean plane let two circles have radii
$R$ and $r$ and centers at distance $x$. Consider quadrilaterals with four distinct vertices
on the first circle whose diagonals meet strictly between both pairs of endpoints and whose
side lines are tangent to the second circle at points of the respective closed sides, with
$r > 0$.

The ATLAS roadmap asks for two implications. First, show that existence of such a
quadrilateral implies $x < R$, $1/(R-x)^2 + 1/(R+x)^2 = 1/r^2$,
$(R^2-x^2)^2 = 2r^2(R^2+x^2)$ and $\sqrt{2}\,r \le R$. Conversely, given $r > 0$,
$x+r < R$ and the reciprocal identity, show that such a quadrilateral exists and that
any prescribed point on the first circle can be its first vertex.

Source: [W. E. Byerly, *The In- and-Circumscribed Quadrilateral*
(pp. 123–126)][byerly1909quadrilateral] (not read; unverified) for existence;
[R. A. Johnson, *Modern Geometry* (§124, Corollary, p. 95;
§125, pp. 95–96)][johnson1929modern] (not read; unverified) for the prescribed vertex and
reciprocal identity. Credits follow the ATLAS roadmap. -/
theorem fuss_theorem_and_converse {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] (outer inner : Sphere P) :
    let R := outer.radius
    let r := inner.radius
    let x := dist inner.center outer.center
    let relation := 1 / (R - x) ^ 2 + 1 / (R + x) ^ 2 = 1 / r ^ 2
    let vertex := fun a : P ↦ ∃ b c d p : P, Function.Injective ![a, b, c, d] ∧
      b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
      inner.IsQuadrilateralIncircle a b c d
    let existsQuad := ∃ a ∈ outer, vertex a
    (existsQuad → x < R ∧ relation ∧ (R ^ 2 - x ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + x ^ 2) ∧
      Real.sqrt 2 * r ≤ R) ∧
    (0 < r → x + r < R → relation → existsQuad ∧ ∀ a ∈ outer, vertex a) := by
  dsimp only
  constructor
  · rintro ⟨a, ha, b, c, d, p, hdist, hb, hc, hd, hac, hbd, hinc⟩
    obtain ⟨hxr, hid⟩ := fuss_center_dist_and_radius_identity hdist ha hb hc hd hac hbd hinc
    obtain ⟨hrel, hle⟩ := fuss_theorem hdist ha hb hc hd hac hbd hinc
    exact ⟨hxr, hrel, hid, hle⟩
  · intro hr hinc hrel
    have hall : ∀ a ∈ outer, ∃ b c d p : P, Function.Injective ![a, b, c, d] ∧
        b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧ Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧
        inner.IsQuadrilateralIncircle a b c d :=
      fun _ ha => fuss_converse_vertex hr hinc hrel ha
    have hdim : Module.finrank ℝ V = 2 := Fact.out
    let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hdim
    let v0 : V := Module.finBasisOfFinrankEq ℝ V hdim 0
    have hv0 : v0 ≠ 0 := (Module.finBasisOfFinrankEq ℝ V hdim).ne_zero 0
    let a0 : P := outer.radius • NormedSpace.normalize v0 +ᵥ outer.center
    have ha0 : a0 ∈ outer := by
      have hRpos : 0 < outer.radius := lt_of_le_of_lt (add_nonneg dist_nonneg hr.le) hinc
      rw [mem_sphere, dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hRpos, NormedSpace.norm_normalize hv0, mul_one]
    exact ⟨⟨a0, ha0, hall a0 ha0⟩, hall⟩

end EuclideanGeometry.Sphere
