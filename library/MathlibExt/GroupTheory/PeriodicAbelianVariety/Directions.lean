/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.High
import Mathlib.Tactic.Linarith

/-! # The two directions of a long translation -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ L A : ℝ} {x y z w o : X} {f g : G}

private theorem far_side (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 20 * δ < shift X f) (x z : X) :
    dist x z + shift X f - 8 * δ ≤ max (dist x (f • z)) (dist x (f⁻¹ • z)) := by
  have H := cross_le h x (f⁻¹ • z) z (f • z)
  have hs : dist (f⁻¹ • z) (f • z) = mv (f ^ 2) z := by
    rw [← dist_smul f, smul_inv_smul, ← mul_smul, ← sq]; rfl
  have h₁ := orbit_lower v h hd f (by linarith) z 1
  rw [Nat.cast_one, one_mul] at h₁
  change mv f z + (shift X f - 6 * δ) ≤ mv (f ^ 2) z at h₁
  rw [hs, dist_comm (f⁻¹ • z) z, show dist z (f⁻¹ • z) = mv f z from mv_inv f z,
    show dist z (f • z) = mv f z from rfl, max_comm, max_add_add_right] at H
  linarith

/-- Distance to the nearer of two opposite translates for two points near the minimum of a
long translation on a hyperbolic vertex space. -/
public theorem near_side (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 20 * δ < shift X f) (hl : δ ≤ L) (hx : mv f x ≤ shift X f + 22 * L)
    (hz : mv f z ≤ shift X f + 22 * L) :
    min (dist x (f • z)) (dist x (f⁻¹ • z)) ≤
      max (dist x z - shift X f) (shift X f - dist x z) + 54 * L := by
  have HH := cross_le h x z (f • z) (f • x)
  have he : dist z (f • x) = dist x (f⁻¹ • z) := by
    rw [← dist_smul f x (f⁻¹ • z), smul_inv_smul, dist_comm]
  rw [he, dist_smul, dist_comm z x, show dist x (f • x) = mv f x from rfl,
    show dist z (f • z) = mv f z from rfl] at HH
  have hf' := far_side v h hd hf x z
  have h₁ := min_add_max (dist x (f • z)) (dist x (f⁻¹ • z))
  have h₂ := le_max_left (dist x z - shift X f) (shift X f - dist x z)
  have h₃ := le_max_right (dist x z - shift X f) (shift X f - dist x z)
  rcases max_choice (dist x z + dist x z) (mv f x + mv f z) with e | e <;>
    rw [e] at HH <;> linarith

private theorem oriented (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 20 * δ < shift X f) (hl : δ ≤ L) (hx : mv f x ≤ shift X f + 22 * L)
    (hz : mv f z ≤ shift X f + 22 * L) (hdx : dist z x ≤ shift X f) :
    dist z x - 27 * L ≤ gromovProduct z x (f • z) ∨
      dist z x - 27 * L ≤ gromovProduct z x (f⁻¹ • z) := by
  rw [dist_comm z x] at hdx
  have H := near_side v h hd hf hl hx hz
  rw [max_eq_right (by linarith : dist x z - shift X f ≤ shift X f - dist x z)] at H
  rw [gromovProduct_eq, gromovProduct_eq, dist_comm z x,
    show dist z (f⁻¹ • z) = mv f z from mv_inv f z, show dist z (f • z) = mv f z from rfl]
  rcases min_choice (dist x (f • z)) (dist x (f⁻¹ • z)) with e | e
  · left; rw [e] at H; linarith [shift_le f z]
  · right; rw [e] at H; linarith [shift_le f z]

private theorem orient_same (h : IsDeltaHyperbolic X δ) {α β : ℝ} {p : X}
    (hx : α ≤ gromovProduct z x p) (hy : β ≤ gromovProduct z y p) :
    min α β - δ ≤ gromovProduct z x y := by
  have he : gromovProduct z y p = gromovProduct z p y := by
    rw [gromovProduct_eq, gromovProduct_eq, add_comm, dist_comm y p]
  rw [he] at hy
  linarith [min_le_min hx hy, h.four_point z x p y]

private theorem orient_three (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 20 * δ < shift X f) (hl : δ ≤ L)
    (hx : mv f x ≤ shift X f + 22 * L) (hy : mv f y ≤ shift X f + 22 * L)
    (hz : mv f z ≤ shift X f + 22 * L) (hw : mv f w ≤ shift X f + 22 * L)
    (hdx : dist z x ≤ shift X f) (hdy : dist z y ≤ shift X f) (hdw : dist z w ≤ shift X f) :
    min (dist z x) (dist z y) - 28 * L ≤ gromovProduct z x y ∨
    min (dist z x) (dist z w) - 28 * L ≤ gromovProduct z x w ∨
    min (dist z y) (dist z w) - 28 * L ≤ gromovProduct z y w := by
  have hh (a b p : X) (ha : dist z a - 27 * L ≤ gromovProduct z a p)
      (hb : dist z b - 27 * L ≤ gromovProduct z b p) :
      min (dist z a) (dist z b) - 28 * L ≤ gromovProduct z a b := by
    have H := orient_same h ha hb
    rw [min_sub_sub_right] at H
    linarith
  rcases oriented v h hd hf hl hx hz hdx with h₁ | h₁ <;>
    rcases oriented v h hd hf hl hy hz hdy with h₂ | h₂ <;>
    rcases oriented v h hd hf hl hw hz hdw with h₃ | h₃
  all_goals first | exact Or.inl (hh _ _ _ h₁ h₂) | exact Or.inr (Or.inl (hh _ _ _ h₁ h₃)) |
    exact Or.inr (Or.inr (hh _ _ _ h₂ h₃))

/-- Overlap estimate for three directions near the shift minimum, under the stated
hyperbolicity, translation and distance bounds. -/
public theorem axis_three (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 20 * δ < shift X f) (hl : δ ≤ L)
    (hx : mv f x ≤ shift X f + 22 * L) (hy : mv f y ≤ shift X f + 22 * L)
    (hz : mv f z ≤ shift X f + 22 * L) (hw : mv f w ≤ shift X f + 22 * L) :
    min (dist z x) (dist z y) - 56 * L ≤ gromovProduct z x y ∨
    min (dist z x) (dist z w) - 56 * L ≤ gromovProduct z x w ∨
    min (dist z y) (dist z w) - 56 * L ≤ gromovProduct z y w := by
  have : Nonempty X := ⟨x⟩
  let R := max (max (dist z x) (dist z y)) (max (dist z w) (20 * δ + 1))
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (shift X f - 6 * δ))
  have hpos : 0 < shift X f - 6 * δ := by linarith
  have h₁ := (div_lt_iff₀ hpos).mp hn
  have hr : 20 * δ + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn' : 1 ≤ n := by
    by_contra! he
    have h₀ : n = 0 := by omega
    rw [h₀, Nat.cast_zero, zero_mul] at h₁
    linarith
  have h₂ : R ≤ shift X (f ^ n) := by
    linarith [shift_power_lower v h hd (g := f) (by linarith) hn']
  have hu (a : X) (ha : mv f a ≤ shift X f + 22 * L) :
      mv (f ^ n) a ≤ shift X (f ^ n) + 22 * (2 * L) := by
    linarith [mv_of_commute v h hd hf ((Commute.refl f).pow_right n) a]
  exact orient_three v h hd (f := f^n) (by linarith) (by linarith : δ ≤ 2 * L)
    (hu x hx) (hu y hy) (hu z hz) (hu w hw)
    ((le_trans (le_max_left _ _) (le_max_left _ _)).trans h₂)
    ((le_trans (le_max_right _ _) (le_max_left _ _)).trans h₂)
    ((le_trans (le_max_left _ _) (le_max_right _ _)).trans h₂) |>.imp
      (by intro; linarith) (fun e => e.imp (by intro; linarith) (by intro; linarith))

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
