/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Centre
import MathlibExt.GroupTheory.SmallDisplacement
import Mathlib.Tactic.Linarith

/-! # Minimum movement and displacement along a power -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ}

/-- Displacement at a vertex. -/
@[expose] public noncomputable def mv (g : G) (x : X) : ℝ := dist x (g • x)

/-- The infimum of the displacements of `g` on `X`. -/
@[expose] public noncomputable def shift (X : Type*) [PseudoMetricSpace X] [MulAction G X]
    (g : G) : ℝ := sInf (Set.range (mv (X := X) g))

omit [IsIsometricSMul G X] in
/-- Displacement is nonnegative. -/
public theorem mv_nonneg (g : G) (x : X) : 0 ≤ mv g x := dist_nonneg

omit [IsIsometricSMul G X] in
/-- Every vertex displacement bounds the infimum. -/
public theorem shift_le (g : G) (x : X) : shift X g ≤ mv g x :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact mv_nonneg _ _⟩ ⟨x, rfl⟩

omit [IsIsometricSMul G X] in
/-- The infimal displacement on a nonempty space is nonnegative. -/
public theorem shift_nonneg [Nonempty X] (g : G) : 0 ≤ shift X g :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact mv_nonneg _ _)

omit [IsIsometricSMul G X] in
/-- A nonempty vertex space contains a point of minimum displacement. -/
public theorem min_vertex [Nonempty X] (v : VertexMetric X) (g : G) :
    ∃ z : X, mv g z = shift X g := by
  classical
  let P (n : ℕ) := ∃ z : X, mv g z = n
  have ex : ∃ n, P n := by
    let x : X := Classical.arbitrary X
    obtain ⟨n, hn⟩ := v.integer x (g • x)
    exact ⟨n, x, hn⟩
  obtain ⟨z, hz⟩ := Nat.find_spec ex
  refine ⟨z, le_antisymm ?_ (shift_le _ _)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := v.integer y (g • y)
  rw [hz, show mv g y = n from hn]
  exact_mod_cast Nat.find_min' ex (show P n from ⟨y, hn⟩)

/-- An isometry and its inverse have the same displacement at each vertex. -/
public theorem mv_inv (g : G) (x : X) : mv g⁻¹ x = mv g x := by
  simpa only [mv, dist_comm] using dist_inv_smul_eq g x

/-- For an isometric action, displacement is subadditive under composition. -/
public theorem mv_mul (g h : G) (x : X) : mv (g * h) x ≤ mv g x + mv h x := by
  simpa only [mv, dist_comm] using dist_mul_smul_le g h x

/-- For an isometric action, the displacement of a power grows at most linearly. -/
public theorem mv_pow (g : G) (x : X) (n : ℕ) : mv (g ^ n) x ≤ n * mv g x := by
  have h := dist_list_prod_smul_le_length_mul (List.replicate n g) x (ε := dist (g • x) x)
    (fun _ hg => by rw [List.eq_of_mem_replicate hg])
  simpa only [mv, List.prod_replicate, List.length_replicate, dist_comm] using h

/-- Changing the origin of an isometry costs at most twice the distance between origins. -/
public theorem mv_other (g : G) (x y : X) : mv g x ≤ 2 * dist x y + mv g y := by
  have h := dist_triangle y (g • y) (g • x)
  rw [dist_smul, dist_comm y x] at h
  unfold mv
  linarith [dist_triangle x y (g • x)]

/-- Inversion preserves infimal displacement for an isometric action. -/
public theorem shift_inv (X : Type*) [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (g : G) : shift X g⁻¹ = shift X g := by
  unfold shift
  rw [show mv (X := X) g⁻¹ = mv g from funext (mv_inv g)]

/-- For an isometric action, simultaneous conjugation and translation preserve displacement. -/
public theorem mv_conj (g h : G) (x : X) : mv (h * g * h⁻¹) (h • x) = mv g x := by
  simp only [mv, mul_smul, inv_smul_smul, dist_smul]

/-- Conjugation preserves infimal displacement for an isometric action. -/
public theorem shift_conj (X : Type*) [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (g h : G) : shift X (h * g * h⁻¹) = shift X g := by
  unfold shift
  congr 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h⁻¹ • x, by rw [← mv_conj g h, smul_inv_smul]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨h • x, mv_conj g h x⟩

private theorem step_dist (g : G) (x : X) (n : ℕ) :
    dist (g • x) (g ^ (n+1) • x) = mv (g ^ n) x := by
  rw [pow_succ', mul_smul, dist_smul]; rfl

/-- Propagation of a positive jump beyond the `2 * δ` error in a hyperbolic space. -/
public theorem orbit_growth (h : IsDeltaHyperbolic X δ) (g : G) (x : X) {a : ℝ}
    (ha : 0 < a) (hs : mv g x + a + 2 * δ ≤ mv (g ^ 2) x) (n : ℕ) :
    mv (g ^ n) x + a ≤ mv (g ^ (n + 1)) x := by
  have hd := h.nonneg
  have hx : a ≤ mv g x := by
    have H : mv (g ^ 2) x ≤ 2 * mv g x := by simpa using mv_pow g x 2
    linarith
  induction n with
  | zero => simpa [mv] using hx
  | succ n ih =>
    have H := cross_le h x (g • x) (g ^ 2 • x) (g ^ (n+2) • x)
    have he : dist (g ^ 2 • x) (g ^ (n+2) • x) = mv (g ^ n) x := by
      rw [show n+2=2+n by omega, pow_add, mul_smul, dist_smul]; rfl
    rw [he, step_dist g x (n+1), step_dist g x 1, pow_one] at H
    change mv (g ^ 2) x + _ ≤ max (mv g x + _) (mv (g ^ (n+2)) x + _) + _ at H
    rcases max_choice (mv g x + mv (g ^ n) x) (mv (g ^ (n+2)) x + mv g x) with e | e <;>
      rw [e] at H <;> linarith

/-- The increase from the first to the second displacement is at most the infimal displacement
plus `2 * δ` in a δ-hyperbolic space. -/
public theorem jump_le_shift (h : IsDeltaHyperbolic X δ) (g : G) (x : X) :
    mv (g ^ 2) x ≤ mv g x + shift X g + 2 * δ := by
  have : Nonempty X := ⟨x⟩
  let a := mv (g ^ 2) x - mv g x - 2 * δ
  by_contra! hf
  have ha : 0 < a := by unfold a; linarith [shift_nonneg (X := X) g]
  have hj : mv g x + a + 2 * δ ≤ mv (g ^ 2) x := by unfold a; linarith
  have hp (n : ℕ) : (n : ℝ) * a ≤ mv (g ^ n) x := by
    induction n with
    | zero => simp [mv]
    | succ n ih => rw [Nat.cast_succ]; linarith [orbit_growth h g x ha hj n]
  have hall : a ≤ shift X g := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist x y / (a - mv g y))
    have hpos : 0 < a - mv g y := sub_pos.mpr hlt
    have hc := (div_lt_iff₀ hpos).mp hn
    linarith [hp n, mv_other (g^n) x y, mv_pow g y n]
  unfold a at hall
  linarith

/-- Hyperbolic interval estimate under the endpoint and cross-distance bounds below. -/
public theorem mv_on_interval (h : IsDeltaHyperbolic X δ) {x y z : X}
    (hz : dist x z + dist z y = dist x y) {g : G} {R : ℝ}
    (hx : mv g x ≤ R + 2 * dist x z) (hy : mv g y ≤ R + 2 * dist z y)
    (hf : dist x (g • y) ≤ R + dist x y) (hr : dist y (g • x) ≤ R + dist x y) :
    mv g z ≤ R + 4 * δ := by
  unfold mv at *
  have p := cross_le h x (g • x) (g • z) (g • y)
  have q := cross_le h y (g • x) (g • z) (g • y)
  simp only [dist_smul] at p q
  have hx' : dist x (g • z) ≤ R + dist x z + 2 * δ := by
    have : max (dist x (g • x) + dist z y) (dist x (g • y) + dist x z) ≤
        R + dist x z + dist x y := max_le (by linarith) (by linarith)
    linarith
  have hy' : dist y (g • z) ≤ R + dist z y + 2 * δ := by
    have : max (dist y (g • x) + dist z y) (dist y (g • y) + dist x z) ≤
        R + dist z y + dist x y := max_le (by linarith) (by linarith)
    linarith
  have : max (dist x z + dist y (g • z)) (dist x (g • z) + dist z y) ≤
      R + dist x y + 2 * δ := max_le (by linarith) (by linarith)
  linarith [cross_le h x z y (g • z)]

/-- On a hyperbolic vertex space, a bound on the displacement at some point between `x` and
its translate in terms of the two-step jump. -/
public theorem midpoint_move (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (g : G) (x : X) : ∃ z : X, dist x z + dist z (g • x) = mv g x ∧
      mv g z ≤ max 1 (mv (g ^ 2) x - mv g x) + 4 * δ := by
  obtain ⟨n, hn⟩ := v.integer x (g • x)
  obtain ⟨z, hx, hz⟩ := v.cut x (g • x) (n / 2) (by rw [hn]; exact_mod_cast Nat.div_le_self n 2)
  have h₁ : (n : ℝ) ≤ 2 * ↑(n / 2) + 1 := by exact_mod_cast show n ≤ 2 * (n / 2) + 1 by omega
  have h₂ : 2 * (↑(n / 2) : ℝ) ≤ ↑n := by exact_mod_cast Nat.mul_div_le n 2
  refine ⟨z, hz, mv_on_interval h hz ?_ ?_ ?_ ?_⟩
  · unfold mv; linarith [le_max_left (1 : ℝ) (dist x ((g ^ 2) • x) - dist x (g • x))]
  · unfold mv; rw [dist_smul]; linarith [le_max_left (1 : ℝ)
      (dist x ((g ^ 2) • x) - dist x (g • x))]
  · rw [← mul_smul, ← sq]
    change mv (g ^ 2) x ≤ _
    linarith [le_max_right (1 : ℝ) (mv (g ^ 2) x - mv g x),
      show mv g x = dist x (g • x) from rfl]
  · rw [dist_self]
    linarith [le_max_left (1 : ℝ) (mv (g ^ 2) x - mv g x), dist_nonneg (x := x) (y := g • x)]

/-- Upper bound on the displacement of `g ^ (n + 1)` in a δ-hyperbolic vertex space with `1 ≤
δ`, charging the initial move once. -/
public theorem orbit_upper (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hδ : 1 ≤ δ)
    (g : G) (x : X) (n : ℕ) :
    mv (g ^ (n+1)) x ≤ mv g x + n * (shift X g + 6 * δ) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨z, hz, hm⟩ := midpoint_move v h g x
  have hl : max 1 (mv (g ^ 2) x - mv g x) ≤ shift X g + 2 * δ :=
    max_le (by linarith [shift_nonneg (X := X) g]) (by linarith [jump_le_shift h g x])
  have H : mv (g ^ n) z ≤ n * (shift X g + 6 * δ) :=
    (mv_pow g z n).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have ht := dist_triangle z (g ^ n • z) (g ^ n • (g • x))
  rw [dist_smul] at ht
  rw [pow_succ]
  unfold mv at *
  rw [mul_smul]
  linarith [dist_triangle x z (g ^ n • (g • x))]

/-- Linear progress from any vertex when `1 ≤ δ` and the infimal displacement exceeds `8 * δ`
in a δ-hyperbolic vertex space. -/
public theorem orbit_lower (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hδ : 1 ≤ δ)
    (g : G) (hg : 8 * δ < shift X g) (x : X) (n : ℕ) :
    mv g x + n * (shift X g - 6 * δ) ≤ mv (g ^ (n+1)) x := by
  obtain ⟨z, _, hm⟩ := midpoint_move v h g x
  have hj : mv g x + (shift X g - 6 * δ) + 2 * δ ≤ mv (g ^ 2) x := by
    rcases max_choice (1 : ℝ) (mv (g ^ 2) x - mv g x) with e | e <;>
      rw [e] at hm <;> linarith [shift_le g z]
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 < shift X g - 6 * δ := by linarith
    rw [Nat.cast_succ]
    linarith [orbit_growth h g x ha hj (n+1)]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
