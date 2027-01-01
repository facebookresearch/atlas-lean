/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Angles
import Mathlib.Tactic.Linarith

/-! # Angular coordinates at a peak obtained by cutting rays -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Metric Spin Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b s p q : M.Node} {δ : ℝ}

/-- A cut on a ray, stopping at the target if the prescribed radius is too large. -/
public structure Ray (s a p : M.Node) (L : ℕ) : Prop where
  /-- The cut lies between the origin and the target. -/
  chord : dist s p + dist p a = dist s a
  /-- The cut distance is the smaller of the chosen radius and the target distance. -/
  length : dist s p = min (L : ℝ) (dist s a)

/-- Rays can be cut at any integer radius. -/
public theorem ray_exists (s a : M.Node) (L : ℕ) : ∃ p, Ray s a p L := by
  rcases le_total (L : ℝ) (dist s a) with h | h
  · obtain ⟨p, hp, he⟩ := M.cuts.cut s a L h
    exact ⟨p, he, by rwa [min_eq_left h]⟩
  exact ⟨a, by simp, (min_eq_right h).symm⟩

/-- A shortest segment avoiding top height has bounded horizontal projection. -/
public theorem under_top (h : ∀ u, dist a u + dist u b = dist a b → level u ≤ M.depth) :
    dist (shadow a) (shadow b) ≤ dist a b * 2 ^ M.depth := by
  obtain ⟨n, hn⟩ := M.cuts.integer a b
  induction n generalizing a with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; subst a; simp
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := M.cuts.cut a b 1 (by rw [hn]; exact_mod_cast Nat.succ_pos n)
    rw [Nat.cast_succ] at hn
    rw [Nat.cast_one] at hz
    have h₁ : dist (shadow a) (shadow z) ≤ 2 ^ M.depth := by
      rcases edge hz with H | H
      · exact H.shadow_le le_rfl (h z he)
      · rw [dist_comm]; exact H.shadow_le le_rfl (h a (by simp))
    have h₂ : ∀ u, dist z u + dist u b = dist z b → level u ≤ M.depth := by
      intro u hu
      apply h
      linarith [dist_triangle a z u, dist_triangle a u b]
    have h₃ := ih h₂ (by linarith)
    rw [← he, hz, add_mul, one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₁ h₃)

variable {L : ℕ} {i : I}

/-- A cut towards a distinct target at radius from one to the cone depth lies below peak
height. -/
public theorem Ray.low (r : Ray (peak i) a p L) (ha : a ≠ peak i) (hl : 1 ≤ L)
    (hr : L ≤ M.depth) : level p ≤ M.depth := by
  have he : 0 < dist (peak i) a := dist_pos.mpr ha.symm
  have hp : 0 < dist (peak i) p := by
    rw [r.length]; exact lt_min (by exact_mod_cast (show 0 < L from hl)) he
  have hq : dist (peak i) p ≤ (L : ℝ) := r.length.le.trans (min_le_left _ _)
  have hr' : (L : ℝ) ≤ M.depth := by exact_mod_cast hr
  cases p with
  | ground => rw [ground_level]; positivity
  | col k x hx j hj => rw [level, height]; exact_mod_cast (show j+1 ≤ M.depth from hj)
  | peak j =>
    have hn : i ≠ j := fun e => by subst j; simp at hp
    linarith [separated M hn, Nat.cast_nonneg (α := ℝ) M.depth]

/-- In a δ-hyperbolic cone graph, cuts at common radius at most the overlap are at distance at
most `4 * δ`. -/
public theorem Ray.matched (r : Ray s a p L) (t : Ray s b q L)
    (h : IsDeltaHyperbolic M.Node δ) (ho : (L : ℝ) ≤ gromovProduct s a b) :
    dist p q ≤ 4 * δ := by
  have hp := r.length.trans (min_eq_left (ho.trans (gromovProduct_le_dist_left _ _ _)))
  have hq := t.length.trans (min_eq_left (ho.trans (gromovProduct_le_dist_right _ _ _)))
  have h₁ : (L : ℝ) ≤ gromovProduct s p a := by rw [gromovProduct_eq]; linarith [r.chord]
  have h₂ : (L : ℝ) - δ ≤ gromovProduct s b q := by
    rw [gromovProduct_comm, gromovProduct_eq]; linarith [t.chord, h.nonneg]
  have H := fork h (fork h h₁ ho) h₂
  rw [gromovProduct_eq] at H
  linarith

/-- In a δ-hyperbolic cone graph, a cut at radius at least the overlap lies within `4 * δ` of
a chord point at the prescribed distance from the endpoint. -/
public theorem Ray.bridge (r : Ray s a p L) (h : IsDeltaHyperbolic M.Node δ)
    (ho : gromovProduct s a b ≤ L) {z : M.Node}
    (hz : dist a z = dist p a) (he : dist a z + dist z b = dist a b) :
    dist p z ≤ 4 * δ := by
  have hd := h.nonneg
  have H := r.length
  rcases min_choice (L : ℝ) (dist s a) with e | e
  · rw [e] at H
    rw [gromovProduct_eq] at ho
    have h₁ := cross_le h s a z b
    rw [dist_comm a z] at h₁
    have h₂ : dist s z ≤ L + 2 * δ := by
      rcases max_choice (dist s a + dist z b) (dist s b + dist z a) with u | u <;>
        rw [u] at h₁ <;> linarith [r.chord, dist_comm a z]
    have h₃ := cross_le h s p a z
    rw [dist_comm p a] at h₃
    rcases max_choice (dist s p + dist a z) (dist s z + dist a p) with u | u <;>
      rw [u] at h₃ <;> linarith [r.chord, dist_comm a p]
  · rw [e] at H
    linarith [r.chord, dist_triangle p a z]

/-- Shadow distance bound for a radial cut and a nearby point at the same distance from the
endpoint, under the stated radius, depth and error bounds. -/
public theorem Ray.bridge_shadow (r : Ray (peak i) a p L)
    (hd : 1 ≤ δ) (hl : 10 * δ ≤ L) (hr : L ≤ M.depth) {z : M.Node}
    (hz : dist a z = dist p a) (he : dist p z ≤ 4 * δ) :
    dist (shadow p) (shadow z) ≤ 4 * δ * 2 ^ M.depth := by
  have H := r.length
  rcases min_choice (L : ℝ) (dist (peak i) a) with e | e
  · rw [e] at H
    have hr' : (L : ℝ) ≤ M.depth := by exact_mod_cast hr
    have ht : tag p = some i := (same_tag (a := peak i) (b := p) (by
      rw [peak_level]; linarith)).symm
    have h₀ := to_peak ht
    rw [dist_comm] at h₀
    exact (shadow_radius (a := p) (b := z) (le_refl M.depth) (by linarith)).trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  · rw [e] at H
    have eq : p = z := dist_le_zero.mp (by linarith [r.chord, dist_triangle p a z])
    rw [eq, dist_self]
    have : 0 ≤ δ := by linarith
    positivity

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
