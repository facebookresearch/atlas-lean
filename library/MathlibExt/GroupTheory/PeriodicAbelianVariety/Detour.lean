/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Radial
import Mathlib.Tactic.Linarith

/-! # Detecting when a chord passes through a peak -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Metric Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b s p q : M.Node}
  {δ : ℝ} {i : I} {L : ℕ}

private theorem below_if_near (h : a ≠ peak i) (he : dist (peak i) a ≤ M.depth) :
    level a ≤ M.depth := by
  cases a with
  | ground => rw [ground_level]; positivity
  | col k x hx j hj => rw [level, height]; exact_mod_cast (show j+1 ≤ M.depth from hj)
  | peak j =>
    have hn : i ≠ j := by intro e; subst j; exact h rfl
    linarith [separated M hn, Nat.cast_nonneg (α := ℝ) M.depth]

private theorem ordered (r : Ray s a p L) (t : Ray s b q L)
    (ho : gromovProduct s a b ≤ L) : dist p a + dist q b ≤ dist a b := by
  rw [gromovProduct_eq] at ho
  have H := r.length
  have K := t.length
  rcases min_choice (L : ℝ) (dist s a) with e | e <;> rw [e] at H <;>
    rcases min_choice (L : ℝ) (dist s b) with u | u <;> rw [u] at K <;>
    linarith [r.chord, t.chord, dist_triangle s a b, dist_triangle s b a, dist_comm a b,
      dist_nonneg (x := a) (y := b)]

private theorem middle (r : Ray s a p L) (t : Ray s b q L) (ho : gromovProduct s a b ≤ L) :
    ∃ z w : M.Node, dist a z = dist p a ∧ dist b w = dist q b ∧
      dist a z + dist z w + dist w b = dist a b ∧ dist z w ≤ 2 * L := by
  have H := ordered r t ho
  obtain ⟨m, hm⟩ := M.cuts.integer p a
  obtain ⟨n, hn⟩ := M.cuts.integer q b
  obtain ⟨z, hz, h₁⟩ := M.cuts.cut a b m (by linarith [dist_nonneg (x := q) (y := b)])
  obtain ⟨w, hw, h₂⟩ := M.cuts.cut b z n (by linarith [dist_comm z b])
  rw [dist_comm b z] at h₂
  rw [dist_comm w z] at h₂
  have e := dist_comm w b
  refine ⟨z, w, hz.trans hm.symm, hw.trans hn.symm, by linarith, ?_⟩
  linarith [r.chord, t.chord, r.length.le.trans (min_le_left _ _),
    t.length.le.trans (min_le_left _ _), dist_triangle a s b, dist_comm s a]

/-- Radial shadow bound for a chord missing the peak, under the stated hyperbolicity, depth
and radius bounds. -/
public theorem Ray.angular (r : Ray (peak i) a p L) (t : Ray (peak i) b q L)
    (h : IsDeltaHyperbolic M.Node δ) (hd : 1 ≤ δ) (hr : 1000 * δ ≤ M.depth)
    (hl : 40 * δ ≤ L) (hl' : (L : ℝ) ≤ 41 * δ)
    (miss : dist a b ≠ dist a (peak i) + dist (peak i) b) :
    dist (shadow p) (shadow q) ≤ 200 * δ * 2 ^ M.depth := by
  have hL : L ≤ M.depth := by exact_mod_cast (show (L : ℝ) ≤ M.depth by linarith)
  have hs := dist_comm a (peak i)
  have hq := dist_comm b (peak i)
  have H := r.length.le.trans (min_le_left _ _)
  by_cases ho : (L : ℝ) ≤ gromovProduct (peak i) a b
  · have k := r.matched t h ho
    have ht : tag p = some i := (same_tag (a := peak i) (b := p) (by
      rw [peak_level]; linarith)).symm
    have e := to_peak ht
    rw [dist_comm] at e
    have ht' := r.length.trans (min_eq_left (ho.trans (gromovProduct_le_dist_left _ _ _)))
    exact (shadow_radius (a := p) (b := q) (le_refl M.depth) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨z, w, hz, hw, he, hm⟩ := middle r t (le_of_not_ge ho)
  have he₁ : dist a z + dist z b = dist a b := by
    linarith [dist_triangle a z b, dist_triangle z w b]
  have he₂ : dist b w + dist w a = dist b a := by
    linarith [dist_triangle b w a, dist_triangle a z w, dist_comm a w, dist_comm b w, dist_comm a b]
  have e₁ := r.bridge h (le_of_not_ge ho) hz he₁
  have e₂ := t.bridge h (b := a) (by rw [gromovProduct_comm]; exact le_of_not_ge ho) hw he₂
  have hl₀ : 10 * δ ≤ L := by linarith
  have h₀ (u : M.Node) (hu : dist z u + dist u w = dist z w) : level u ≤ M.depth := by
    apply below_if_near (i := i)
    · intro eq; subst u
      exact miss (by linarith [dist_triangle a z (peak i), dist_triangle (peak i) w b,
        dist_triangle a (peak i) b])
    · linarith [dist_triangle (peak i) p z, dist_triangle (peak i) z u,
        dist_nonneg (x := u) (y := w)]
  have h₁ := r.bridge_shadow hd hl₀ hL hz e₁
  have h₂ := t.bridge_shadow hd hl₀ hL hw e₂
  have h₃ := (under_top h₀).trans (mul_le_mul_of_nonneg_right
    (show dist z w ≤ 82 * δ by linarith) (by positivity))
  have h₄ : 0 ≤ δ * 2 ^ M.depth := mul_nonneg (by linarith) (by positivity)
  linarith [dist_triangle (shadow p) (shadow z) (shadow q),
    dist_triangle (shadow z) (shadow w) (shadow q), dist_comm (shadow q) (shadow w)]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
