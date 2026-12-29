/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # From a fixed movement threshold to the affine bound -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- Commutation of pairs moving two distant vertices by at most one prescribed amount. -/
@[expose] public def ShortMovers (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X]
    (A R : ℝ) : Prop :=
  ∀ (g h : G) (x y : X), A < dist x y →
    mv g x ≤ R → mv g y ≤ R → mv h x ≤ R → mv h y ≤ R → Commute g h

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ r A : ℝ} {x y z : X} {g h : G}

private theorem along (p : IsDeltaHyperbolic X δ)
    (hx : mv g x ≤ r) (hy : mv g y ≤ r) (hz : 2 * r ≤ dist x z)
    (he : dist x z + dist y z ≤ dist x y + r) :
    dist x (g • z) ≤ dist x (g • y) + dist x z - dist x y + 2 * δ := by
  have H := cross_le p x (g • x) (g • z) (g • y)
  rw [dist_smul, dist_smul, dist_smul, dist_comm z y] at H
  unfold mv at hx hy
  have hl := dist_triangle x (g • y) y
  rw [dist_comm (g • y) y] at hl
  rcases max_choice (dist x (g • x) + dist y z) (dist x (g • y) + dist x z) with e | e <;>
    rw [e] at H <;> linarith [dist_nonneg (x := x) (y := g • x)]

private theorem opposite (p : IsDeltaHyperbolic X δ)
    (hx : mv g x ≤ r) (hy : mv g y ≤ r) (hd : r ≤ dist x y) :
    dist x (g • y) + dist y (g • x) ≤ 2 * dist x y + 2 * δ := by
  have H := cross_le p x y (g • y) (g • x)
  rw [dist_smul, dist_comm y x] at H
  unfold mv at hx hy
  rcases max_choice (dist x y + dist x y) (dist x (g • x) + dist y (g • y)) with e | e <;>
    rw [e] at H <;> linarith

private theorem excess (p : IsDeltaHyperbolic X δ) (hd : r ≤ dist x y)
    (hx : mv g x ≤ r) (hy : mv g y ≤ r) (hz : 2 * r ≤ dist x z) (hw : 2 * r ≤ dist y z)
    (he : dist x z + dist y z ≤ dist x y + r) :
    dist x (g • z) + dist y (g • z) ≤ dist x z + dist y z + 6 * δ := by
  have h₁ := along p hx hy hz he
  have h₂ := along p hy hx hw (by rw [dist_comm y x]; linarith)
  rw [dist_comm y x] at h₂
  linarith [opposite p hx hy hd]

private theorem inside (hx : mv g x ≤ r) (hz : 4 * r ≤ dist x z) : 2 * r ≤ dist x (g • z) := by
  have H := dist_triangle (g • x) x (g • z)
  rw [dist_smul, dist_comm (g • x) x] at H
  unfold mv at hx
  linarith [dist_nonneg (x := x) (y := g • x)]

private theorem composition (p : IsDeltaHyperbolic X δ) (hr : 100 * δ < r)
    (hd : r ≤ dist x y) (gx : mv g x ≤ r) (gy : mv g y ≤ r) (hx : mv h x ≤ r) (hy : mv h y ≤ r)
    (hz : 4 * r ≤ dist x z) (hw : 4 * r ≤ dist y z)
    (he : dist x z + dist y z ≤ dist x y + 6 * δ) :
    dist x (g • h • z) ≤ dist x (g • y) + dist x (h • y) + dist x z - 2 * dist x y + 4 * δ := by
  have hp := p.nonneg
  have H := excess p hd hx hy (by linarith) (by linarith) (z := z) (by linarith)
  have H₁ := along p gx gy (inside hx hz) (by linarith)
  have H₂ := along p hx hy (by linarith : 2 * r ≤ dist x z) (by linarith)
  linarith

private theorem diagonal (p : IsDeltaHyperbolic X δ) (hr : 100 * δ < r)
    (hd : r ≤ dist x y) (gx : mv g x ≤ r) (gy : mv g y ≤ r) (hx : mv h x ≤ r) (hy : mv h y ≤ r)
    (hz : 4 * r ≤ dist x z) (hw : 4 * r ≤ dist y z)
    (he : dist x z + dist y z ≤ dist x y + 6 * δ) :
    dist x (g • h • z) + dist y (h • g • z) ≤ dist x y + 18 * δ := by
  have h₁ := composition p hr hd gx gy hx hy hz hw he
  have h₂ := composition p hr (by rwa [dist_comm y x] : r ≤ dist y x) hy hx gy gx hw hz
    (by rw [dist_comm y x]; linarith)
  rw [dist_comm y x] at h₂
  linarith [opposite p gx gy hd, opposite p hx hy hd]

private theorem comm_small (p : IsDeltaHyperbolic X δ) (hr : 100 * δ < r)
    (hd : r ≤ dist x y) (gx : mv g x ≤ r) (gy : mv g y ≤ r) (hx : mv h x ≤ r) (hy : mv h y ≤ r)
    (hz : 4 * r ≤ dist x z) (hw : 4 * r ≤ dist y z)
    (he : dist x z + dist y z ≤ dist x y + 6 * δ) :
    mv ((h * g)⁻¹ * (g * h)) z ≤ 20 * δ := by
  unfold mv
  rw [← dist_smul (h * g) z, ← mul_smul, mul_inv_cancel_left, mul_smul, mul_smul]
  have H := cross_le p x (h • g • z) y (g • h • z)
  rw [dist_comm (h • g • z) y] at H
  have h₁ := diagonal p hr hd gx gy hx hy hz hw he
  have h₂ := diagonal p hr hd hx hy gx gy hz hw he
  linarith [max_le h₂ h₁]

private theorem deep (hx : mv g x ≤ r) (hz : 6 * r ≤ dist x z) : 4 * r ≤ dist x (g • z) := by
  have H := dist_triangle (g • x) x (g • z)
  rw [dist_smul, dist_comm (g • x) x] at H
  unfold mv at hx
  linarith [dist_nonneg (x := x) (y := g • x)]

private theorem comm_pair (p : IsDeltaHyperbolic X δ) (hr : 100 * δ < r)
    (hd : r ≤ dist x y) (gx : mv g x ≤ r) (gy : mv g y ≤ r) (hx : mv h x ≤ r) (hy : mv h y ≤ r)
    (hz : 6 * r ≤ dist x z) (hw : 6 * r ≤ dist y z) (he : dist x z + dist y z = dist x y) :
    let u := (h * g)⁻¹ * (g * h)
    mv u z ≤ 20 * δ ∧ mv (g⁻¹ * u * (g⁻¹)⁻¹) z ≤ 20 * δ := by
  let u := (h * g)⁻¹ * (g * h)
  have h₀ := p.nonneg
  refine ⟨comm_small p hr hd gx gy hx hy (by linarith) (by linarith) (by linarith), ?_⟩
  have H := excess p hd gx gy (z := z) (by linarith) (by linarith) (by linarith)
  have hu : mv u (g • z) ≤ 20 * δ :=
    comm_small p hr hd gx gy hx hy (deep gx hz) (deep gy hw) (by linarith)
  simpa only [inv_smul_smul] using (mv_conj u g⁻¹ (g • z)).le.trans hu

omit [IsIsometricSMul G X] in
private theorem commute_of_pair (rig : ConjRigid G)
    (hc : let u := (h * g)⁻¹ * (g * h); Commute u (g⁻¹ * u * (g⁻¹)⁻¹)) : Commute g h := by
  let u := (h * g)⁻¹ * (g * h)
  have hu : Commute u g⁻¹ := rig _ _ hc
  have H : Commute g (h⁻¹ * g * (h⁻¹)⁻¹) := by
    have hgu : Commute g u := by simpa using hu.symm.inv_left
    have hm := (Commute.refl g).mul_right hgu
    rw [show g * u = h⁻¹ * g * (h⁻¹)⁻¹ by unfold u; group] at hm
    exact hm
  simpa using (rig _ _ H).inv_right

/-- The affine mover bound from the `100 * δ` threshold for a conjugacy-rigid action on a
δ-hyperbolic vertex space with `1 ≤ δ` and `0 ≤ A`. -/
public theorem ShortMovers.affine (s : ShortMovers G X A (100 * δ)) (v : VertexMetric X)
    (p : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ha : 0 ≤ A) (rig : ConjRigid G) :
    Movers G X A := by
  intro g h x y r hxy gx gy hx hy
  have h₀ := (mv_nonneg g x).trans gx
  by_cases hr : r ≤ 100 * δ
  · exact s g h x y (by linarith) (gx.trans hr) (gy.trans hr) (hx.trans hr) (hy.trans hr)
  have h₁ := lt_of_not_ge hr
  have hn := Nat.le_ceil (6 * r)
  have hn' := Nat.ceil_lt_add_one (by linarith : 0 ≤ 6 * r)
  obtain ⟨z, hz, he⟩ := v.cut x y ⌈6 * r⌉₊ (by linarith)
  obtain ⟨w, hw, he'⟩ := v.cut y x ⌈6 * r⌉₊ (by rw [dist_comm]; linarith)
  rw [dist_comm z y] at he
  rw [dist_comm w x, dist_comm y x, add_comm] at he'
  have H := comm_pair p h₁ (by linarith : r ≤ dist x y) gx gy hx hy
    (by linarith : 6 * r ≤ dist x z) (by linarith) he
  have K := comm_pair p h₁ (by linarith : r ≤ dist x y) gx gy hx hy
    (by linarith : 6 * r ≤ dist x w) (by linarith) he'
  apply commute_of_pair rig
  exact s _ _ z w (by linarith [dist_triangle x z w])
    (H.1.trans (by linarith)) (K.1.trans (by linarith)) (H.2.trans (by linarith))
    (K.2.trans (by linarith))

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
