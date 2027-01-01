/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Wide
import Mathlib.Tactic.Linarith

/-! # Lines associated to short primitive elements -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric Subgroup

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {m k : ℕ} [NeZero k] {t : G}

/-- Linear lower bound for displacement of positive powers of an infinite-order element after
coarsening, under drift on a δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem power_far (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (dr : Drift G X δ m) (ht : ¬ IsOfFinOrder t) {n : ℕ} (hn : 1 ≤ n)
    (x : Wide X k) : (n : ℝ) ≤ mv (t ^ n) x * k * m := by
  have : Nonempty X := ⟨x.val⟩
  have H := dr t ht
  have hm := shift_power_lower v h hd (g := t ^ m) (by linarith) hn
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hm
  have hv : mv (t ^ n) x.val ≤ mv (t ^ n) x * k := Wide.old_le x (t ^ n • x)
  have h₁ := mul_le_mul_of_nonneg_left (show 6 * δ + 1 ≤ shift X (t ^ m) by linarith)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h₂ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith [shift_le ((t ^ n) ^ m) x.val, mv_pow (t ^ n) x.val m]

/-- An infinite-order generator of its centraliser with shift at most `100`, and the first
power reaching shift `10000`, bounded above by `11000`. -/
public structure Axis (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] where
  /-- Generator of the cyclic centraliser. -/
  root : G
  /-- The root has infinite order. -/
  long : ¬ IsOfFinOrder root
  /-- Commuting with the root is equivalent to belonging to its cyclic subgroup. -/
  primitive (a : G) : Commute a root ↔ a ∈ zpowers root
  /-- The shift of the root is at most `100`. -/
  short : shift X root ≤ 100
  /-- First exponent at which the shift reaches `10000`. -/
  jump : ℕ
  /-- The chosen power has shift at least `10000`. -/
  lower : 10000 ≤ shift X (root ^ jump)
  /-- The chosen power has shift at most `11000`. -/
  upper : shift X (root ^ jump) ≤ 11000
  /-- Smaller natural powers have shift below `10000`. -/
  least (i : ℕ) : i < jump → shift X (root ^ i) < 10000

namespace Axis

variable [Nonempty X]

/-- In a nonempty 4-hyperbolic vertex space, if the shift is at most `100` and a power reaches
`10000`, the first such power has shift at most `11000`. -/
public theorem choose_jump (v : VertexMetric X) (h : IsDeltaHyperbolic X 4)
    (hshort : shift X t ≤ 100) (hfar : ∃ n : ℕ, 10000 ≤ shift X (t ^ n)) :
    ∃ n : ℕ, 10000 ≤ shift X (t ^ n) ∧ shift X (t ^ n) ≤ 11000 ∧
      ∀ i < n, shift X (t ^ i) < 10000 := by
  classical
  let n := Nat.find hfar
  have hn : 10000 ≤ shift X (t ^ n) := Nat.find_spec hfar
  have hmin (i : ℕ) (hi : i < n) : shift X (t ^ i) < 10000 := lt_of_not_ge (Nat.find_min hfar hi)
  refine ⟨n, hn, ?_, hmin⟩
  obtain ⟨z, hz⟩ := min_vertex v (t ^ n)
  have hne : n ≠ 0 := by
    intro he
    have hi : mv (t ^ n) z = 0 := by rw [he, pow_zero, mv, one_smul, dist_self]
    linarith
  have hh := hmin (n-1) (by omega)
  have H {a : G} (hc : Commute (t ^ n) a) : mv a z ≤ shift X a + 48 := by
    linarith [mv_of_commute v h (by norm_num) (by linarith : (20 : ℝ) * 4 < shift X (t ^ n)) hc z]
  have h₁ := H (((Commute.refl t).pow_left n).pow_right (n-1))
  have h₂ := H ((Commute.refl t).pow_left n)
  have h₃ := mv_mul (t ^ (n-1)) t z
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₃
  linarith

/-- The element chosen to determine the line's geometry. -/
@[expose] public def step (a : Axis G X) : G := a.root ^ a.jump

/-- A tube of vertices with bounded displacement under the selected step. -/
@[expose] public def tube (a : Axis G X) : Set X := {x | mv a.step x ≤ 11000}

omit [IsIsometricSMul G X] in
/-- The tube is nonempty in a nonempty vertex space. -/
public theorem inhabited (a : Axis G X) (v : VertexMetric X) : a.tube.Nonempty := by
  obtain ⟨z, hz⟩ := min_vertex v a.step
  exact ⟨z, hz.le.trans a.upper⟩

omit [Nonempty X] in
private theorem shift_mem (a : Axis G X) (g : G) (hg : g ∈ zpowers a.root) {x : X}
    (hx : x ∈ a.tube) : g • x ∈ a.tube := by
  have hc := ((a.primitive g).mpr hg).pow_right a.jump
  change dist (g • x) (a.step • (g • x)) ≤ 11000
  rw [← mul_smul, step, ← hc.eq, mul_smul, dist_smul]
  exact hx

omit [IsIsometricSMul G X] [Nonempty X] in
private theorem nearest (v : VertexMetric X) (a : Axis G X) (x z : X) :
    ∃ i : ℤ, ∀ j : ℤ, dist x (a.step ^ i • z) ≤ dist x (a.step ^ j • z) := by
  classical
  let good (r : ℕ) := ∃ j : ℤ, dist x (a.step ^ j • z) = r
  have hex : ∃ r, good r := by
    obtain ⟨r, hr⟩ := v.integer x z
    exact ⟨r, 0, by simpa using hr⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨i, fun j => ?_⟩
  obtain ⟨r, hr⟩ := v.integer x (a.step ^ j • z)
  rw [hi, hr]
  exact_mod_cast Nat.find_min' hex (show good r from ⟨j, hr⟩)

omit [Nonempty X] in
/-- In a 4-hyperbolic vertex space, a point moved by the step by at most `11010` is within
`15000` of the step orbit of any minimiser. -/
public theorem cover (a : Axis G X) (v : VertexMetric X) (h : IsDeltaHyperbolic X 4)
    (x z : X) (hx : mv a.step x ≤ 11010) (hz : mv a.step z = shift X a.step) :
    ∃ i : ℤ, dist x (a.step ^ i • z) ≤ 15000 := by
  have : Nonempty X := ⟨z⟩
  obtain ⟨i, hi⟩ := nearest v a x z
  have h₁ := hi (1+i)
  have h₂ := hi (-1+i)
  rw [zpow_add, zpow_one, mul_smul] at h₁
  rw [zpow_add, zpow_neg, zpow_one, mul_smul] at h₂
  have hu : mv a.step (a.step ^ i • z) = mv a.step z := by
    unfold mv
    rw [← mul_smul, ((Commute.refl a.step).zpow_right i).eq, mul_smul, dist_smul]
  have hlo : 10000 ≤ shift X a.step := a.lower
  have hhi : shift X a.step ≤ 11000 := a.upper
  have H := near_side v h (by norm_num) (f := a.step) (by linarith)
    (by norm_num : (4 : ℝ) ≤ 50) (x := x) (z := a.step ^ i • z) (by linarith) (by linarith)
  refine ⟨i, ?_⟩
  rcases max_choice (dist x (a.step ^ i • z) - shift X a.step)
      (shift X a.step - dist x (a.step ^ i • z)) with e | e <;>
    rw [e] at H <;> linarith [le_min h₁ h₂]

/-- In a 4-hyperbolic vertex space, points between tube vertices are within `15000` of the
tube. -/
public theorem convex (a : Axis G X) (v : VertexMetric X) (h : IsDeltaHyperbolic X 4)
    {x y z : X} (hx : x ∈ a.tube) (hy : y ∈ a.tube)
    (hz : dist x z + dist z y = dist x y) : ∃ w ∈ a.tube, dist z w ≤ 15000 := by
  obtain ⟨u, hu⟩ := min_vertex v a.step
  have hm : mv a.step z ≤ 11010 := (move_of_between h hz _ _ hx hy).trans (by norm_num)
  obtain ⟨i, hi⟩ := a.cover v h z u hm hu
  exact ⟨_, a.shift_mem _ (Subgroup.zpow_mem _ (Subgroup.pow_mem _ (mem_zpowers _) _) i)
    (show u ∈ a.tube from hu.le.trans a.upper), hi⟩

end Axis

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
