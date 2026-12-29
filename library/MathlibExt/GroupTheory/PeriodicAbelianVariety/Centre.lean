/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.Linarith

/-! # Bounding the powers of an isometry at a common vertex -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- Integral distances with a cut at each integer from zero to the endpoint distance. -/
public structure VertexMetric (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Every distance is a natural number viewed in `ℝ`. -/
  integer (x y : X) : ∃ n : ℕ, dist x y = n
  /-- Each integer up to the distance occurs as a cut along the interval. -/
  cut (x y : X) (n : ℕ) (hn : n ≤ dist x y) :
    ∃ z : X, dist x z = n ∧ dist x z + dist z y = dist x y

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- Under `IsDeltaHyperbolic X δ`, the four-point distance inequality has error `2 * δ`. -/
public theorem cross_le (h : IsDeltaHyperbolic X δ) (a b c d : X) :
    dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c) + 2 * δ := by
  have H := h.four_point a b c d
  simp only [gromovProduct_eq] at H
  rcases le_total ((dist a b + dist a c - dist b c) / 2)
      ((dist a c + dist a d - dist c d) / 2) with h₁ | h₁
  · rw [min_eq_left h₁] at H
    linarith [le_max_right (dist a b + dist c d) (dist a d + dist b c)]
  · rw [min_eq_right h₁] at H
    linarith [le_max_left (dist a b + dist c d) (dist a d + dist b c)]

/-- On a δ-hyperbolic interval, an isometric action moves each point by at most the common
endpoint bound plus `2 * δ`. -/
public theorem move_of_between {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : IsDeltaHyperbolic X δ) {x y z : X} (hz : dist x z + dist z y = dist x y)
    (g : G) (b : ℝ) (hx : dist x (g • x) ≤ b) (hy : dist y (g • y) ≤ b) :
    dist z (g • z) ≤ b + 2 * δ := by
  have h₁ : dist y (g • z) ≤ b + dist z y := by
    calc
      _ ≤ dist y (g • y) + dist (g • y) (g • z) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_smul, dist_comm y z]; gcongr
  have h₂ : dist x (g • z) ≤ b + dist x z := by
    calc
      _ ≤ dist x (g • x) + dist (g • x) (g • z) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_smul]; gcongr
  have H := cross_le h x z y (g • z)
  rcases max_choice (dist x z + dist y (g • z)) (dist x (g • z) + dist z y) with e | e <;>
    rw [e] at H <;> linarith

private theorem exists_radius {G : Type*} [Group G] [MulAction G X]
    (g : G) (x : X) (n : ℕ) : ∃ r : ℕ, ∀ i ≤ n, dist x (g ^ i • x) ≤ r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := exists_nat_ge (dist x (g ^ (n+1) • x))
    refine ⟨max r s, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact hs.trans (by exact_mod_cast le_max_right r s)
    · exact (hr i (by omega)).trans (by exact_mod_cast le_max_left r s)

/-- Radius reduction for the intersection of two balls in a hyperbolic vertex space, with
centre separation exceeding `2 * b + 4 * δ + 6` for radius difference `b ≥ 0`. -/
public theorem radius_le (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    {x y : X} {r b : ℝ} (hb : 0 ≤ b) (hd : 2 * b + 4 * δ + 6 < dist x y) :
    ∃ z : X, ∀ w : X, dist x w ≤ r → dist y w ≤ r + b → dist z w ≤ r - 1 := by
  obtain ⟨n, hn⟩ := v.integer x y
  obtain ⟨z, hx, hz⟩ := v.cut x y (n / 2) (by rw [hn]; exact_mod_cast Nat.div_le_self n 2)
  refine ⟨z, fun w h₁ h₂ => ?_⟩
  have h₃ : (n : ℝ) ≤ 2 * ↑(n / 2) + 1 := by exact_mod_cast show n ≤ 2 * (n / 2) + 1 by omega
  have h₄ : 2 * (↑(n / 2) : ℝ) ≤ ↑n := by exact_mod_cast Nat.mul_div_le n 2 |>.trans_eq (by rfl)
  have H := cross_le h x z y w
  rcases max_choice (dist x z + dist y w) (dist x w + dist z y) with e | e <;>
    rw [e] at H <;> linarith

/-- A common displacement bound for powers up to `n` in a hyperbolic vertex space, in terms of
the displacement of the `n`th power at `x`. -/
public theorem exists_orbit_centre {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (g : G) (x : X) (n : ℕ) :
    ∃ c : X, ∀ j ≤ n, dist c (g ^ j • c) ≤ 2 * dist x (g ^ n • x) + 4 * δ + 6 := by
  classical
  let good (r : ℕ) := ∃ c : X, ∀ i ≤ n, dist c (g ^ i • x) ≤ r
  have hex : ∃ r, good r := by
    obtain ⟨r, hr⟩ := exists_radius g x n
    exact ⟨r, x, hr⟩
  let r := Nat.find hex
  obtain ⟨c, hc⟩ : good r := Nat.find_spec hex
  refine ⟨c, fun j hj => ?_⟩
  by_contra! hd
  obtain ⟨z, hz⟩ := radius_le (r := r) v h dist_nonneg hd
  have hw : ∀ i ≤ n, dist z (g ^ i • x) ≤ (r : ℝ) - 1 := by
    intro i hi
    refine hz _ (hc i hi) ?_
    by_cases hji : j ≤ i
    · have e : g ^ i • x = g ^ j • (g ^ (i - j) • x) := by
        rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hji]
      rw [e, dist_smul]
      exact (hc (i-j) (by omega)).trans (le_add_of_nonneg_right dist_nonneg)
    · have e : g ^ j • (g ^ (n - j + i) • x) = g ^ i • (g ^ n • x) := by
        rw [← mul_smul, ← mul_smul, ← pow_add, ← pow_add, show j + (n-j+i) = i+n by omega]
      calc
        _ ≤ dist (g ^ j • c) (g ^ j • (g ^ (n-j+i) • x)) +
            dist (g ^ j • (g ^ (n-j+i) • x)) (g ^ i • x) := dist_triangle _ _ _
        _ ≤ _ := by
          rw [dist_smul, e, dist_smul, dist_comm (g ^ n • x) x]
          exact add_le_add_left (hc (n-j+i) (by omega)) _
  have hr : 1 ≤ r := by
    have := hw 0 (Nat.zero_le _)
    have : (1 : ℝ) ≤ r := by linarith [dist_nonneg (x := z) (y := g ^ (0 : ℕ) • x)]
    exact_mod_cast this
  exact Nat.find_min hex (m := r-1) (by change r-1 < r; omega)
    ⟨z, fun i hi => by rw [Nat.cast_sub hr, Nat.cast_one]; exact hw i hi⟩

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
