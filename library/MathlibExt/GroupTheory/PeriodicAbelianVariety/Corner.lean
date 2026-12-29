/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Directions
import Mathlib.Tactic.Linarith

/-! # Junctions between consecutive labelled segments -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ L A : ℝ} {x y z w : X} {f g : G}

/-- The movement of the point differs only slightly from the translation minimum. -/
@[expose] public def Near (f : G) (L : ℝ) (x : X) : Prop := mv f x ≤ shift X f + 22 * L

/-- The endpoints of a segment are moved little by the same nonidentity element. -/
@[expose] public def Stroke (G : Type*) [Group G] [MulAction G X] (L : ℝ) (x y : X) : Prop :=
  ∃ g : G, g ≠ 1 ∧ mv g x ≤ L ∧ mv g y ≤ L

/-- Long arms near the shift minimum of `f` meeting with noncommuting small movers. -/
@[expose] public def Corner (f : G) (L : ℝ) (z : X) : Prop :=
  Near f L z ∧ ∃ (a b : X) (r s : G), Near f L a ∧ Near f L b ∧
    10 ^ 7 * L < dist z a ∧ 10 ^ 7 * L < dist z b ∧
    ¬ Commute r s ∧ mv r z ≤ L ∧ mv r a ≤ L ∧ mv s z ≤ L ∧ mv s b ≤ L

private theorem small_at_cut (h : IsDeltaHyperbolic X δ) (hl : δ ≤ L)
    (hm : dist z x + dist z y ≤ dist x y + 1000 * L)
    (hx : mv g x ≤ L) (hy : mv g y ≤ L) : mv g z ≤ 1003 * L := by
  have h₁ := dist_triangle x (g • x) (g • z)
  have h₂ := dist_triangle y (g • y) (g • z)
  rw [dist_smul, dist_comm x z] at h₁
  rw [dist_smul, dist_comm y z] at h₂
  have H := cross_le h x z y (g • z)
  rw [dist_comm x z] at H
  unfold mv at *
  rcases max_choice (dist z x + dist y (g • z)) (dist x (g • z) + dist z y) with e | e <;>
    rw [e] at H <;> linarith

private theorem match_label (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (ac : Movers G X A) (ha : 0 ≤ A) (hA : A ≤ L) (hl : δ ≤ L)
    (hf : 20 * δ < shift X f) (hx : Near f L x) (hy : Near f L y)
    (hz : Near f L z) (hw : Near f L w)
    (hm : dist z x + dist z y ≤ dist x y + 1000 * L)
    (hx' : 10 ^ 7 * L < dist z x) (hy' : 10 ^ 7 * L < dist z y) (hw' : 10 ^ 7 * L < dist z w)
    {r : G} (hr : mv r z ≤ L) (hr' : mv r w ≤ L) (hg : mv g x ≤ L) (hg' : mv g y ≤ L) :
    Commute g r := by
  by_contra hne
  have h₁ := small_at_cut h hl hm hg hg'
  have h₂ := overlap_le v h hd ac ha (by linarith : 0 ≤ 1003 * L) hne h₁
    (show mv g x ≤ 1003 * L by linarith) (by linarith) (show mv r w ≤ 1003 * L by linarith)
  have h₃ := overlap_le v h hd ac ha (by linarith : 0 ≤ 1003 * L) hne h₁
    (show mv g y ≤ 1003 * L by linarith) (by linarith) (show mv r w ≤ 1003 * L by linarith)
  have h₄ : 2 * gromovProduct z x y ≤ 1000 * L := by rw [gromovProduct_eq]; linarith
  rcases axis_three v h hd hf hl hx hy hz hw with e | e | e
  · linarith [lt_min hx' hy']
  · linarith [lt_min hx' hw']
  · linarith [lt_min hy' hw']

/-- Exclusion of a corner from the interior of another labelled segment under the stated
action, scale, near-minimum and interval-excess bounds. -/
public theorem Corner.excluded (c : Corner f L z) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ac : Movers G X A) (ct : RigidCentre G)
    (ha : 0 ≤ A) (hA : A ≤ L) (hl : δ ≤ L) (hf : 20 * δ < shift X f)
    (hx : Near f L x) (hy : Near f L y) (p : Stroke G L x y)
    (hm : dist z x + dist z y ≤ dist x y + 1000 * L) :
    dist z x ≤ 10 ^ 7 * L ∨ dist z y ≤ 10 ^ 7 * L := by
  obtain ⟨hz, a, b, r, s, ha', hb', da, db, hrs, hr, hr', hs, hs'⟩ := c
  obtain ⟨u, hu, h₁, h₂⟩ := p
  by_contra! H
  have e₁ := match_label v h hd ac ha hA hl hf hx hy hz ha' hm H.1 H.2 da hr hr' h₁ h₂
  have e₂ := match_label v h hd ac ha hA hl hf hx hy hz hb' hm H.1 H.2 db hs hs' h₁ h₂
  exact hrs (ct _ _ _ hu e₁.symm e₂)

/-- Interval excess of `w` near an interior cut `z`, under the near-minimum, translation and
distance bounds below. -/
public theorem mid_overlap (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hl : δ ≤ L) (hf : 20 * δ < shift X f)
    (hx : Near f L x) (hy : Near f L y) (hz : Near f L z) (hw : Near f L w)
    (hm : dist z x + dist z y = dist x y) (hx' : 100 * L < dist z x)
    (hy' : 100 * L < dist z y) (h₁ : dist z w ≤ dist z x) (h₂ : dist z w ≤ dist z y) :
    dist w x + dist w y ≤ dist x y + 1000 * L := by
  rcases axis_three v h hd hf hl hx hy hz hw with e | e | e
  · rw [gromovProduct_eq] at e; linarith [lt_min hx' hy']
  · rw [min_eq_right h₁, gromovProduct_eq, dist_comm x w] at e
    linarith [dist_triangle w z y, dist_comm w z]
  · rw [min_eq_right h₂, gromovProduct_eq, dist_comm y w] at e
    linarith [dist_triangle w z x, dist_comm w z]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
