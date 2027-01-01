/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Axis
import Mathlib.Tactic.Linarith

/-! # Projections to distinct short cyclic lines -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric Subgroup

variable {X : Type*} [MetricSpace X] {C : ℝ}

/-- A uniform neighbourhood of the set contains every chord of the set. -/
@[expose] public def Thick (Y : Set X) (C : ℝ) : Prop :=
  ∀ ⦃x y z : X⦄, x ∈ Y → y ∈ Y → dist x z + dist z y = dist x y →
    ∃ w ∈ Y, dist z w ≤ C

/-- A nearest vertex of a nonempty subset. -/
@[expose] public def Foot (Y : Set X) (x a : X) : Prop :=
  a ∈ Y ∧ ∀ y ∈ Y, dist x a ≤ dist x y

/-- Each nonempty subset in a vertex metric has a nearest point to any given point. -/
public theorem exists_foot (v : VertexMetric X) {Y : Set X} (hY : Y.Nonempty) (x : X) :
    ∃ p, Foot Y x p := by
  classical
  let P (n : ℕ) := ∃ p ∈ Y, dist x p = n
  obtain ⟨p, hp⟩ := hY
  obtain ⟨n, hn⟩ := v.integer x p
  have ex : ∃ n, P n := ⟨n, p, hp, hn⟩
  obtain ⟨z, hz, he⟩ := Nat.find_spec ex
  refine ⟨z, hz, fun y hy => ?_⟩
  obtain ⟨r, hr⟩ := v.integer x y
  rw [he, hr]
  exact_mod_cast Nat.find_min' ex (show P r from ⟨y, hy, hr⟩)

variable {Y : Set X} {x y a b : X}

/-- Excess estimate from a nearest point to any point of a `15000`-thick set in a 4-hyperbolic
vertex space. -/
public theorem Foot.angle (fa : Foot Y x a) (v : VertexMetric X) (h : IsDeltaHyperbolic X 4)
    (hy : Thick Y 15000) (hb : b ∈ Y) : dist x a + dist a b ≤ dist x b + 31000 := by
  by_contra! hh
  have hn : (15100 : ℕ) ≤ dist a b := by
    norm_num; linarith [dist_triangle x a b, dist_triangle x b a, dist_comm a b]
  obtain ⟨z, hz, h₁⟩ := v.cut a b 15100 hn
  norm_num at hz
  obtain ⟨w, hw, h₂⟩ := hy fa.1 hb h₁
  have H := cross_le h x a z b
  rcases max_choice (dist x a + dist z b) (dist x b + dist a z) with e | e <;>
    rw [e] at H <;> linarith [fa.2 w hw, dist_triangle x z w]

/-- Excess bound via two nearest points at least `40000` apart on a `15000`-thick set in a
4-hyperbolic vertex space. -/
public theorem Foot.chord (fa : Foot Y x a) (fb : Foot Y y b) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X 4) (hy : Thick Y 15000) (hab : 40000 ≤ dist a b) :
    dist x a + dist a b + dist b y ≤ dist x y + 63000 := by
  have H := cross_le h x a b y
  have H₁ := fa.angle v h hy fb.1
  have H₂ := fb.angle v h hy fa.1
  rw [dist_comm b a, dist_comm y b, dist_comm y a] at H₂
  rcases max_choice (dist x a + dist b y) (dist x y + dist a b) with e | e <;>
    rw [e] at H <;> linarith

/-- Nearest-point projection to a `15000`-thick set in a 4-hyperbolic vertex space increases
distances by at most `63000`. -/
public theorem Foot.bound (fa : Foot Y x a) (fb : Foot Y y b) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X 4) (hy : Thick Y 15000) : dist a b ≤ dist x y + 63000 := by
  by_cases he : 40000 ≤ dist a b
  · linarith [fa.chord fb v h hy he, dist_nonneg (x := x) (y := a), dist_nonneg (x := b) (y := y)]
  · linarith [dist_nonneg (x := x) (y := y)]

private theorem small_on_chord {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    {g : G} {z : X} {r s : ℝ} (h : IsDeltaHyperbolic X 4) (hx : mv g x ≤ r)
    (hy : mv g y ≤ r) (hz : dist x z + dist z y ≤ dist x y + s) : mv g z ≤ r + s + 8 := by
  have H := cross_le h x z y (g • z)
  have H₁ := dist_triangle x (g • x) (g • z)
  have H₂ := dist_triangle y (g • y) (g • z)
  rw [dist_smul] at H₁
  rw [dist_smul, dist_comm y z] at H₂
  unfold mv at *
  rcases max_choice (dist x z + dist y (g • z)) (dist x (g • z) + dist z y) with e | e <;>
    rw [e] at H <;> linarith

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] [Nonempty X]

omit [IsIsometricSMul G X] in
/-- Under `RigidCentre G`, axes generating distinct cyclic subgroups have noncommuting steps. -/
private theorem Axis.independent (p q : Axis G X) (ct : RigidCentre G)
    (hne : zpowers p.root ≠ zpowers q.root) : ¬ Commute p.step q.step := by
  intro he
  have hnt (a : Axis G X) : a.step ≠ 1 := by
    intro ha
    let x : X := Classical.arbitrary X
    have H := a.lower.trans (shift_le a.step x)
    rw [ha, mv, one_smul, dist_self] at H
    norm_num at H
  have h₁ := ct _ _ _ (hnt p) ((Commute.refl p.root).pow_right p.jump) he
  have h₂ := ct _ _ _ (hnt q) h₁ ((Commute.refl q.root).pow_left q.jump)
  exact hne (le_antisymm (zpowers_le.mpr ((q.primitive _).mp h₂))
    (zpowers_le.mpr ((p.primitive _).mp h₂.symm)))

/-- For axes generating distinct cyclic subgroups, projections of one tube onto the other have
diameter at most `8000000` under the stated vertex, hyperbolicity, mover and centraliser
conditions. -/
public theorem Axis.project (p q : Axis G X) (v : VertexMetric X) (h : IsDeltaHyperbolic X 4)
    (ac : Movers G X 3) (ct : RigidCentre G) (hne : zpowers p.root ≠ zpowers q.root)
    (hx : x ∈ p.tube) (hy : y ∈ p.tube) (fa : Foot q.tube x a) (fb : Foot q.tube y b) :
    dist a b ≤ 8000000 := by
  by_contra! he
  have hc := fa.chord fb v h (fun _ _ _ => q.convex v h) (by linarith)
  have ha : mv p.step a ≤ 74008 := (small_on_chord h (g := p.step) (r := 11000)
    (s := 63000) hx hy (by linarith [dist_triangle a b y])).trans (by norm_num)
  have hb : mv p.step b ≤ 74008 := (small_on_chord h (g := p.step) (r := 11000)
    (s := 63000) hx hy (by linarith [dist_triangle x a b])).trans (by norm_num)
  exact p.independent q ct hne (ac p.step q.step a b 74008 (by linarith) ha hb
    ((show mv q.step a ≤ 11000 from fa.1).trans (by norm_num))
    ((show mv q.step b ≤ 11000 from fb.1).trans (by norm_num)))

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
