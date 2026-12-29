/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Lift
public import Mathlib.GroupTheory.QuotientGroup.Basic
import MathlibExt.Topology.MetricSpace.OrbitQuotient
import Mathlib.Tactic.Linarith

/-! # Quotienting a vertex metric by a normal subgroup -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open MulAction Metric QuotientGroup

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Integral metric and action data on a normal orbit quotient. -/
public structure Factor (K : Subgroup G) [K.Normal] (f : X → ℝ) (B : ℝ) where
  /-- Vertex space of the quotient. -/
  Y : Type
  /-- The quotient vertex space carries a metric. -/
  [metric : MetricSpace Y]
  /-- The quotient group acts on the quotient vertex space. -/
  [action : MulAction (G ⧸ K) Y]
  /-- The quotient action is isometric. -/
  [iso : IsIsometricSMul (G ⧸ K) Y]
  /-- Projection of vertices to the quotient. -/
  π : X → Y
  /-- Height induced on the quotient. -/
  ht : Y → ℝ
  /-- Every quotient vertex has a lift. -/
  onto : Function.Surjective π
  /-- The group and vertex projections satisfy the lifting and gap conditions. -/
  projection : Projection (mk' K) π ht B
  /-- Projecting a vertex preserves its prescribed height. -/
  lift_ht (x : X) : ht (π x) = f x
  /-- The quotient has integral distances and integer cuts. -/
  vertex : VertexMetric Y

attribute [instance] Factor.metric Factor.action Factor.iso

namespace Factor

variable {K : Subgroup G} [K.Normal] {Y : Type} [MetricSpace Y]

omit [IsIsometricSMul G X] [MetricSpace X] [MetricSpace Y] in
private theorem act_exists (π : X → Y) (sur : Function.Surjective π)
    (eq : ∀ x y, π x = π y ↔ ∃ u ∈ K, u • x = y) :
    ∃ _ : MulAction (G ⧸ K) Y, ∀ (g : G) (x : X), π (g • x) = mk' K g • π x := by
  classical
  let q := mk' K
  have hs : Function.Surjective q := mk'_surjective K
  let T (a : G ⧸ K) (y : Y) := π (Function.surjInv hs a • Function.surjInv sur y)
  have E (g : G) (x : X) : π (g • x) = T (q g) (π x) := by
    have e₁ := Function.surjInv_eq hs (q g)
    have e₂ := Function.surjInv_eq sur (π x)
    obtain ⟨u, hu, he⟩ := (eq x _).mp e₂.symm
    refine (eq _ _).mpr ⟨Function.surjInv hs (q g) * u * g⁻¹, ?_, ?_⟩
    · apply (QuotientGroup.eq_one_iff _).mp
      change q _ = 1
      rw [map_mul, map_mul, map_inv, e₁, show q u = 1 from (QuotientGroup.eq_one_iff _).mpr hu]
      simp
    · rw [mul_smul, inv_smul_smul, mul_smul, he]
  let A : MulAction (G ⧸ K) Y := {
    smul := T
    one_smul := by
      intro y
      obtain ⟨x, rfl⟩ := sur y
      change T 1 (π x) = π x
      simpa only [one_smul, map_one] using (E 1 x).symm
    mul_smul := by
      intro a b y
      obtain ⟨g, rfl⟩ := hs a
      obtain ⟨u, rfl⟩ := hs b
      obtain ⟨x, rfl⟩ := sur y
      change T (q g * q u) (π x) = T (q g) (T (q u) (π x))
      rw [← map_mul, ← E (g*u) x, ← E u x, ← E g (u • x), mul_smul] }
  exact ⟨A, E⟩

private theorem metric_iso (π : X → Y) (sur : Function.Surjective π)
    (short : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (lift : ∀ x y, ∃ z, π z = y ∧ dist x z = dist (π x) y)
    [MulAction (G ⧸ K) Y] (eq : ∀ g x, π (g • x) = mk' K g • π x) :
    IsIsometricSMul (G ⧸ K) Y := by
  have h (a : G ⧸ K) (y w : Y) : dist (a • y) (a • w) ≤ dist y w := by
    obtain ⟨g, rfl⟩ := mk'_surjective K a
    obtain ⟨x, rfl⟩ := sur y
    obtain ⟨z, rfl, he⟩ := lift x w
    rw [← eq, ← eq, ← he]
    exact (short _ _).trans_eq (dist_smul _ _ _)
  refine ⟨fun a => isometry_iff_dist_eq.mpr (fun y w => le_antisymm (h a y w) ?_)⟩
  simpa using h a⁻¹ (a • y) (a • w)

omit [IsIsometricSMul G X] in
private theorem closest (K : Subgroup G) (v : VertexMetric X) (x y : X) :
    ∃ g : K, dist x (g • y) = infDist x (orbit K y) := by
  classical
  let P (n : ℕ) := ∃ g : K, dist x (g • y) = n
  have H : ∃ n, P n := by
    obtain ⟨n, hn⟩ := v.integer x y
    exact ⟨n, 1, by simpa using hn⟩
  obtain ⟨g, hg⟩ := Nat.find_spec H
  refine ⟨g, le_antisymm (le_infDist_orbit_iff.mpr fun u => ?_) (infDist_orbit_le_dist_smul x y g)⟩
  obtain ⟨n, hn⟩ := v.integer x (u • y)
  rw [hg, hn]
  exact_mod_cast Nat.find_min' H (show P n from ⟨u, hn⟩)

omit [IsIsometricSMul G X] in
private theorem cuts (v : VertexMetric X) (π : X → Y) (sur : Function.Surjective π)
    (short : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (lift : ∀ x y, ∃ z, π z = y ∧ dist x z = dist (π x) y) : VertexMetric Y := by
  constructor
  · intro y z
    obtain ⟨x, rfl⟩ := sur y
    obtain ⟨w, _, hw⟩ := lift x z
    rw [← hw]; exact v.integer x w
  · intro y z n hn
    obtain ⟨x, rfl⟩ := sur y
    obtain ⟨w, rfl, hw⟩ := lift x z
    obtain ⟨t, ht, he⟩ := v.cut x w n (by rwa [hw])
    have h₀ := dist_triangle (π x) (π t) (π w)
    exact ⟨π t, by linarith [short x t, short t w], by linarith [short x t, short t w]⟩

/-- Existence of a normal orbit quotient with vertex metric and descended height for an
isometric action with invariant Lipschitz height and the stated low-height displacement gap. -/
public theorem exists_factor (K : Subgroup G) [K.Normal] (v : VertexMetric X) (f : X → ℝ)
    (hf : ∀ (g : G) (x : X), f (g • x) = f x) (hl : ∀ x y, f y ≤ f x + dist x y)
    {B : ℝ} (gap : ∀ x g, f x ≤ B + 1 → g ∈ K → g ≠ 1 → 3 * B + 3 < dist x (g • x)) :
    Nonempty (Factor K f B) := by
  let Y := orbitRel.Quotient K X
  let π : X → Y := Quotient.mk (orbitRel K X)
  have sur : Function.Surjective π := Quotient.mk_surjective
  have eq (x y : X) : π x = π y ↔ ∃ u ∈ K, u • x = y := by
    constructor
    · intro h
      obtain ⟨u, hu⟩ := Quotient.exact h.symm
      exact ⟨u.val, u.property, hu⟩
    · rintro ⟨u, hu, rfl⟩; symm; exact Quotient.sound ⟨(⟨u, hu⟩ : K), rfl⟩
  have : IsIsometricSMul K X := ⟨fun g => isometry_smul X g.val⟩
  let d := orbitRel.Quotient.infDist (Γ := K) (X := X)
  let m : MetricSpace Y := {
    dist := d
    dist_self := by
      intro y; obtain ⟨x, rfl⟩ := sur y
      exact Metric.infDist_zero_of_mem (mem_orbit_self (M := K) x)
    dist_comm := by
      intro a b; obtain ⟨x, rfl⟩ := sur a; obtain ⟨y, rfl⟩ := sur b
      exact infDist_orbit_comm (Γ := K) x y
    dist_triangle := by
      intro a b c; obtain ⟨x, rfl⟩ := sur a; obtain ⟨y, rfl⟩ := sur b; obtain ⟨z, rfl⟩ := sur c
      exact infDist_orbit_triangle (Γ := K) x y z
    eq_of_dist_eq_zero := by
      intro a b h; obtain ⟨x, rfl⟩ := sur a; obtain ⟨y, rfl⟩ := sur b
      obtain ⟨g, hg⟩ := closest K v x y
      have he : x = g • y := dist_eq_zero.mp (hg.trans h)
      exact Quotient.sound ⟨g, he.symm⟩ }
  have short (x y : X) : dist (π x) (π y) ≤ dist x y :=
    infDist_le_dist_of_mem (mem_orbit_self (M := K) y)
  have lift (x : X) (y : Y) : ∃ z, π z = y ∧ dist x z = dist (π x) y := by
    obtain ⟨w, rfl⟩ := sur y
    obtain ⟨g, hg⟩ := closest K v x w
    exact ⟨g • w, Quotient.sound ⟨g, rfl⟩, hg⟩
  obtain ⟨A, equiv⟩ := act_exists π sur eq
  have iso := metric_iso π sur short lift equiv
  let ht : Y → ℝ := Quotient.lift f (by rintro _ _ ⟨g, rfl⟩; exact hf g.val _)
  refine ⟨⟨Y, π, ht, sur, ⟨mk'_surjective _, short, lift, ?_, equiv, ?_, ?_⟩,
    fun _ => rfl, cuts v π sur short lift⟩⟩
  · intro x y h
    obtain ⟨g, hg, e⟩ := (eq x y).mp h
    exact ⟨g, (QuotientGroup.eq_one_iff _).mpr hg, e⟩
  · exact fun x g h hg => gap x g h ((QuotientGroup.eq_one_iff _).mp hg)
  · intro a b
    obtain ⟨x, rfl⟩ := sur a
    obtain ⟨y, rfl, e⟩ := lift x b
    rw [← e]; exact hl x y

end Factor

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
