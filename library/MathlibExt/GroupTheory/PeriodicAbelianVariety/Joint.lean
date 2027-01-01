/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Movement
import Mathlib.Tactic.Linarith

/-! # The directions of small translations at a joint minimum -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E : ℝ} {x y : G} {o : X}

/-- A point attaining the joint displacement of two elements. -/
public structure Balanced (x y : G) (o : X) (E : ℝ) : Prop where
  /-- The first move at the given vertex is at most `E`. -/
  left : mv x o ≤ E
  /-- The second move at the given vertex is at most `E`. -/
  right : mv y o ≤ E
  /-- At every vertex the larger of the two moves is at least `E`. -/
  minimal (p : X) : E ≤ max (mv x p) (mv y p)

/-- The bound on cancellation at a product of two movements. -/
@[expose] public def Seam (o : X) (s : ℝ) (a b : G) : Prop :=
  mv a o + mv b o - s ≤ mv (a*b) o

omit [IsIsometricSMul G X] in
/-- Interchanging the movers does not affect joint minimality. -/
public theorem Balanced.swap (p : Balanced x y o E) : Balanced y x o E :=
  ⟨p.right, p.left, fun z => by rw [max_comm]; exact p.minimal z⟩

/-- For an isometric action, inverting the first mover preserves joint minimality. -/
public theorem Balanced.inv (p : Balanced x y o E) : Balanced x⁻¹ y o E :=
  ⟨by rw [mv_inv]; exact p.left, p.right, fun z => by rw [mv_inv]; exact p.minimal z⟩

private theorem decrease (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (he : 1000 * δ ≤ E)
    (hx : mv x o ≤ E) (hl : shift X x ≤ E / 10) {z : X}
    (hz : dist o z + dist z (x • o) = dist o (x • o))
    (h₁ : 20 * δ ≤ dist o z) (h₂ : dist o z ≤ 21 * δ) : mv x z ≤ E - 30 * δ := by
  have h₃ : mv x (x • o) = mv x o := dist_smul _ _ _
  have h₄ : dist o (x • (x • o)) ≤ mv x o + shift X x + 2 * δ := by
    rw [← mul_smul, ← sq]; exact jump_le_shift h x o
  have h₅ : dist o (x • o) = mv x o := rfl
  refine (mv_on_interval h hz (g := x) (R := E - 34 * δ) ?_ ?_ ?_ ?_).trans (by linarith)
  · linarith
  · linarith [dist_nonneg (x := z) (y := x • o)]
  · linarith
  · rw [dist_self]; linarith [mv_nonneg x o]

private theorem cut_twenty (v : VertexMetric X) (hd : 1 ≤ δ) (a b : X) (hm : 21 * δ ≤ dist a b) :
    ∃ z, dist a z + dist z b = dist a b ∧ 20 * δ ≤ dist a z ∧ dist a z ≤ 21 * δ := by
  have h₁ := Nat.floor_le (show 0 ≤ 21 * δ by linarith)
  have h₂ := Nat.lt_floor_add_one (21 * δ)
  obtain ⟨z, h₃, h₄⟩ := v.cut a b _ (h₁.trans hm)
  exact ⟨z, h₄, by linarith, by linarith⟩

/-- At a joint minimum `E ≥ 1000 * δ`, the first move is at least `E - 100 * δ` if the second
shift is at most `E / 10` on a δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem Balanced.high (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (he : 1000 * δ ≤ E)
    (hy : shift X y ≤ E / 10) : E - 100 * δ ≤ mv x o := by
  by_contra! hl
  have h₁ : E ≤ mv y o := by
    have H := p.minimal o
    rcases max_choice (mv x o) (mv y o) with e | e <;> rw [e] at H <;> linarith
  obtain ⟨z, hz, hz₁, hz₂⟩ := cut_twenty v hd o (y • o) (by change _ ≤ mv y o; linarith)
  have hm := decrease h hd he p.right hy hz hz₁ hz₂
  have H := p.minimal z
  rcases max_choice (mv x z) (mv y z) with e | e <;>
    rw [e] at H <;> linarith [mv_other x z o, dist_comm z o]

/-- Overlap bound at a large joint minimum for two small shifts on a hyperbolic vertex space. -/
private theorem Balanced.separate (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (he : 1000 * δ ≤ E)
    (hx : shift X x ≤ E / 10) (hy : shift X y ≤ E / 10) :
    gromovProduct o (x • o) (y • o) ≤ 100 * δ := by
  by_contra! hf
  have hp := p.high v h hd he hy
  have hq := p.swap.high v h hd he hx
  obtain ⟨z, hz, hz₁, hz₂⟩ := cut_twenty v hd o (x • o) (by change _ ≤ mv x o; linarith)
  obtain ⟨w, hw, hw₁, hw₂⟩ := cut_twenty v hd o (y • o) (by change _ ≤ mv y o; linarith)
  have h₁ := decrease h hd he p.left hx hz hz₁ hz₂
  have h₂ := decrease h hd he p.right hy hw hw₁ hw₂
  have ha : 20 * δ ≤ gromovProduct o z (x • o) := by rw [gromovProduct_eq]; linarith
  have hb : 20 * δ ≤ gromovProduct o (y • o) w := by
    rw [gromovProduct_eq, dist_comm (y • o) w]; linarith
  have hc : 19 * δ ≤ gromovProduct o z (y • o) :=
    le_trans (b := min (gromovProduct o z (x • o)) (gromovProduct o (x • o) (y • o)) - δ)
      (by linarith [le_min ha (show 20 * δ ≤ gromovProduct o (x • o) (y • o) by linarith)])
      (h.four_point _ _ _ _)
  have hh : 18 * δ ≤ gromovProduct o z w := by
    have H := h.four_point o z (y • o) w
    linarith [le_min hc (show 19 * δ ≤ gromovProduct o (y • o) w by linarith)]
  rw [gromovProduct_eq] at hh
  have H := p.minimal z
  rcases max_choice (mv x z) (mv y z) with e | e <;>
    rw [e] at H <;> linarith [mv_other y z w]

/-- In an isometric action, the cancellation bound is equivalent to a bound on twice the
overlap of the two based rays. -/
public theorem seam_iff {a b : G} {s : ℝ} : Seam o s a b ↔
    2 * gromovProduct o (a⁻¹ • o) (b • o) ≤ s := by
  have H : dist (a⁻¹ • o) (b • o) = mv (a*b) o := by
    rw [← dist_smul a, smul_inv_smul, mv, mul_smul]
  rw [gromovProduct_eq, H, show dist o (a⁻¹ • o) = mv a o from mv_inv a o,
    show dist o (b • o) = mv b o from rfl]
  unfold Seam
  constructor <;> intro <;> linarith

/-- Cancellation at a large joint minimum of small shifts in a hyperbolic vertex space. -/
public theorem Balanced.seam (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (he : 1000 * δ ≤ E)
    (hx : shift X x ≤ E / 10) (hy : shift X y ≤ E / 10) : Seam o (200 * δ) x y := by
  rw [seam_iff]
  linarith [p.inv.separate v h hd he (by rwa [shift_inv]) hy]

private theorem pow_dir (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hδ : 10 ^ 20 * δ ≤ E) (hx : shift X x ≤ E / 10 ^ 10)
    (hm : E / 1000 ≤ mv (x ^ 100000) o) :
    200 * δ < gromovProduct o (x • o) (x ^ 100000 • o) := by
  have ht := orbit_upper v h hd x o 99998
  have h₁ : mv (x ^ 99999) o ≤ mv x o + 99998 * (shift X x + 6 * δ) := by
    simpa only [Nat.cast_ofNat] using ht
  have hw : dist (x • o) (x ^ 100000 • o) = mv (x ^ 99999) o := by
    rw [show (100000 : ℕ) = 99999+1 by decide, pow_succ', mul_smul, dist_smul]; rfl
  rw [gromovProduct_eq, hw]
  change _ < (mv x o + mv (x ^ 100000) o - _) / 2
  linarith

/-- Cancellation estimate at a joint minimum for two long powered moves under the small-shift
and scale bounds below. -/
public theorem Balanced.pow_seam (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (hδ : 10 ^ 20 * δ ≤ E)
    (hx : shift X x ≤ E / 10 ^ 10) (hy : shift X y ≤ E / 10 ^ 10)
    (hm : E / 1000 ≤ mv (x ^ 100000) o) (hn : E / 1000 ≤ mv (y ^ 100000) o) :
    Seam o (300 * δ) (x ^ 100000) (y ^ 100000) := by
  rw [seam_iff, ← inv_pow]
  have ha := pow_dir v h hd hδ (x := x⁻¹) (o := o) (by rwa [shift_inv]) (by rwa [inv_pow, mv_inv])
  have hb := pow_dir v h hd hδ hy hn
  have hs := p.inv.separate v h hd (by linarith) (by rw [shift_inv]; linarith) (by linarith)
  by_contra! hf
  let u := (x⁻¹ ^ 100000) • o
  let w := (y ^ 100000) • o
  have hl : 140 * δ ≤ gromovProduct o (x⁻¹ • o) w := by
    have H := h.four_point o (x⁻¹ • o) u w
    have hmin : 150 * δ ≤ min (gromovProduct o (x⁻¹ • o) u) (gromovProduct o u w) :=
      le_min (by unfold u; linarith) (by unfold u w; linarith)
    linarith
  have H := h.four_point o (x⁻¹ • o) w (y • o)
  have hrev : gromovProduct o w (y • o) = gromovProduct o (y • o) w := by
    rw [gromovProduct_eq, gromovProduct_eq, dist_comm w (y • o), add_comm (dist o w)]
  have hmin : 140 * δ ≤ min (gromovProduct o (x⁻¹ • o) w) (gromovProduct o w (y • o)) :=
    le_min hl (by rw [hrev]; unfold w; linarith)
  linarith

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
