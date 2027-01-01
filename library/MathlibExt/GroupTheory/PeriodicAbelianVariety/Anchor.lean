/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Seam
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Centralizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # A word detecting large joint displacement -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E A : ℝ} {x y g f : G} {o : X}

/-- For a commuting pair with first shift greater than `20 * δ`, a bound for the second move
in terms of the first move’s excess over its shift on a δ-hyperbolic vertex space with `1 ≤
δ`. -/
public theorem mv_of_commute (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (hg : 20 * δ < shift X g) (hc : Commute g f) (o : X) :
    mv f o ≤ shift X f + mv g o - shift X g + 12 * δ := by
  obtain ⟨z, _, hm⟩ := midpoint_move v h g o
  have hj : mv g o + (shift X g - 6 * δ) + 2 * δ ≤ mv (g ^ 2) o := by
    rcases max_choice (1 : ℝ) (mv (g ^ 2) o - mv g o) with e | e <;>
      rw [e] at hm <;> linarith [shift_le g z]
  linarith [move_centralizer v h o hc (by linarith : 10 * δ < shift X g - 6 * δ) hj]

/-- The scaled shift of the first of two commuting elements is bounded by the product shift,
the second scaled shift and a hyperbolicity error on a nonempty δ-hyperbolic vertex space with
`1 ≤ δ`. -/
public theorem commute_shift [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (hc : Commute g f) (n m : ℕ) :
    n * shift X g ≤ shift X (g ^ n * f ^ m) + m * shift X f + (20 * n + 24) * δ := by
  have h₀ := shift_nonneg (X := X) (g ^ n * f ^ m)
  have h₁ := mul_nonneg (Nat.cast_nonneg m) (shift_nonneg (X := X) f)
  have h₂ := mul_nonneg (Nat.cast_nonneg n) h.nonneg
  by_cases hg : 20 * δ < shift X g
  · obtain ⟨z, hz⟩ := min_vertex v g
    have h₃ := mv_of_commute v h hd hg (hc.pow_right m) z
    have h₄ := mv_of_commute v h hd hg ((Commute.refl g).pow_right n |>.mul_right
      (hc.pow_right m)) z
    obtain ⟨u, hu⟩ := min_vertex v f
    have h₅ := mv_pow f u m
    rw [hu] at h₅
    have h₆ := mv_mul (g ^ n * f ^ m) (f ^ m)⁻¹ z
    rw [mul_inv_cancel_right, mv_inv] at h₆
    cases n with
    | zero => rw [Nat.cast_zero]; linarith
    | succ n =>
      have h₇ := orbit_lower v h hd g (by linarith) z n
      have h₈ := shift_le (f ^ m) u
      rw [Nat.cast_succ] at *
      linarith [mul_nonneg (Nat.cast_nonneg n) h.nonneg]
  · linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hg) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem short_centralizer (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (o : X) (hc : Commute g f) (h₁ : 500 * δ < mv g o)
    (h₂ : 2 * mv g o ≤ mv (g ^ 2) o + 204 * δ) : mv f o ≤ shift X f + 212 * δ := by
  have H := move_centralizer v h o hc (k := mv g o - 206 * δ) (by linarith) (by linarith)
  linarith

private theorem move_seam (h : IsDeltaHyperbolic X δ)
    (hc : Commute (x * y) f) (hp : Seam o (200 * δ) x y) :
    mv f (x • o) ≤ mv f o + 202 * δ := by
  have H := cross_le h o (x • o) ((x * y) • o) (f • (x • o))
  have ht := dist_triangle ((x * y) • o) (f • ((x * y) • o)) (f • (x • o))
  have hr : dist ((x * y) • o) (f • ((x * y) • o)) = mv f o := by
    rw [← mul_smul, ← hc.eq, mul_smul (x * y), dist_smul]; rfl
  rw [hr, dist_smul, mul_smul, dist_smul, dist_comm (y • o) o] at ht
  have hl := dist_triangle o (f • o) (f • (x • o))
  rw [dist_smul] at hl
  rw [show dist (x • o) ((x * y) • o) = mv y o from by rw [mul_smul, dist_smul]; rfl] at H
  rw [← mul_smul] at ht
  unfold Seam at hp
  unfold mv at *
  rcases max_choice (dist o (x • o) + dist ((x * y) • o) (f • (x • o)))
      (dist o (f • (x • o)) + dist o (y • o)) with e | e <;> rw [e] at H <;> linarith

private theorem not_commute_left (rig : ConjRigid G) (hab : ¬ Commute x y) :
    ¬ Commute x ⁅x, y⁆ := by
  intro hh
  have H := hh.inv_right.mul_right (Commute.refl x)
  rw [show ⁅x, y⁆⁻¹ * x = y * x * y⁻¹ by rw [commutatorElement_def]; group] at H
  exact hab (rig _ _ H)

private theorem not_commute_right (rig : ConjRigid G) (hab : ¬ Commute x y) :
    ¬ Commute y ⁅x, y⁆ := by
  intro hh
  apply not_commute_left rig (x := y) (y := x) (fun e => hab e.symm)
  simpa only [commutatorElement_inv] using hh.inv_right

private theorem force_one (ac : Movers G X A) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (he : 10 ^ 20 * δ ≤ E) (ha : 10000 * A ≤ E)
    (hx : E - 100 * δ ≤ mv x o) (hp : Seam o (200 * δ) x y)
    (hc : Commute (x * y) g) (hg : mv g o ≤ E / 500)
    (hm : mv (x ^ 100000) o ≤ E / 1000) : Commute (x ^ 100000) g := by
  have h₁ := move_seam h hc hp
  have h₂ : mv (x ^ 100000) (x • o) = mv (x ^ 100000) o := by
    unfold mv
    rw [← mul_smul, ← pow_succ, pow_succ', mul_smul, dist_smul]
  apply ac _ _ o (x • o) (E / 300)
  · change _ < mv x o; linarith
  · linarith
  · linarith
  · linarith
  · linarith

private theorem not_short_commuting (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (hd : 1 ≤ δ) (he : 10 ^ 20 * δ ≤ E) (ha : 10000 * A ≤ E)
    (hx : shift X x ≤ E / 10 ^ 10) (hy : shift X y ≤ E / 10 ^ 10)
    (hne : ¬ Commute (x ^ 100000) (y ^ 100000))
    (hu : shift X ⁅x ^ 100000, y ^ 100000⁆ ≤ E / 1000) :
    ¬ Commute (x * y) ⁅x ^ 100000, y ^ 100000⁆ := by
  intro hc
  have e₁ : 1000 * δ ≤ E := by linarith
  have h₁ : shift X x ≤ E / 10 := by linarith
  have h₂ : shift X y ≤ E / 10 := by linarith
  have h₃ := p.high v h hd e₁ h₂
  have h₄ := p.swap.high v h hd e₁ h₁
  have h₅ := p.seam v h hd e₁ h₁ h₂
  have h₆ := p.swap.seam v h hd e₁ h₂ h₁
  have hj := h₅.jump h h₆ (by linarith) (by linarith)
  have hl : 500 * δ < mv (x * y) o := by unfold Seam at h₅; linarith
  have h₇ := short_centralizer v h hd o hc hl (by linarith)
  rcases p.short_power v h hd he hx hy hu with h₈ | h₈
  · exact not_commute_left rig hne (force_one ac h hd he ha h₃ h₅ hc (by linarith) h₈)
  · have hi := hc.inv_left
    rw [mul_inv_rev] at hi
    have hm : mv (y⁻¹ ^ 100000) o ≤ E / 1000 := by rwa [inv_pow, mv_inv]
    have hs : Seam o (200 * δ) y⁻¹ x⁻¹ := by
      unfold Seam at *
      rwa [← mul_inv_rev, mv_inv, mv_inv, mv_inv, add_comm]
    have H := force_one ac h hd he ha (by rwa [mv_inv]) hs hi (by linarith) hm
    rw [inv_pow] at H
    exact not_commute_right rig hne (by simpa using H.inv_left)

private theorem small_inputs [Nonempty X] (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (he : 10 ^ 40 * (δ + A + 1) ≤ E) (r : Reflects G 100000) (hne : ¬ Commute x y)
    (hu : shift X ⁅x ^ 100000, y ^ 100000⁆ ≤ E / 10 ^ 16) :
    shift X x ≤ E / 10 ^ 10 ∧ shift X y ≤ E / 10 ^ 10 := by
  have h₁ := comm_lower v h ac rig hd ha (le_refl 100000) r hne
  have h₂ := comm_lower v h ac rig hd ha (le_refl 100000) r
    (a := y) (b := x) (fun e => hne e.symm)
  rw [← commutatorElement_inv, shift_inv] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  constructor <;> linarith

/-- The word combining a power of a commutator of powers with a power of the product. -/
@[expose] public def anchor (x y : G) : G :=
  ⁅x ^ 100000, y ^ 100000⁆ ^ 1000000000000000000000000 * (x * y) ^ 100000

/-- Anchor shift at a large joint minimum for a noncommuting pair under the action and
reflection hypotheses below. -/
public theorem anchor_large (p : Balanced x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (hd : 1 ≤ δ) (ha : 0 ≤ A) (he : 10 ^ 40 * (δ + A + 1) ≤ E)
    (r : Reflects G 100000) (r' : Reflects G 1000000000000000000000000)
    (hne : ¬ Commute x y) : E / 10 ^ 8 ≤ shift X (anchor x y) := by
  have : Nonempty X := ⟨o⟩
  let U := ⁅x ^ 100000, y ^ 100000⁆
  have hne' : ¬ Commute (x ^ 100000) (y ^ 100000) := fun H => hne (r _ _ (r _ _ H).symm).symm
  have ht : 10 ^ 20 * δ ≤ E := by linarith
  have he' : 10000 * A ≤ E := by linarith
  by_contra! hl
  change shift X (U ^ 1000000000000000000000000 * (x * y) ^ 100000) < _ at hl
  by_cases hc : Commute (x * y) U
  · have H := commute_shift v h hd hc.symm 1000000000000000000000000 100000
    norm_num only [Nat.cast_ofNat] at H
    have hw : shift X (x * y) ≤ 2 * E := by
      linarith [shift_le (x * y) o, mv_mul x y o, p.left, p.right]
    have hu : shift X U ≤ E / 10 ^ 16 := by linarith
    obtain ⟨hx, hy⟩ := small_inputs v h ac rig hd ha he r hne hu
    exact not_short_commuting p v h ac rig hd ht he' hx hy hne'
      (show shift X U ≤ E / 1000 by linarith) hc
  · have H := product_lower v h ac rig hd ha (by decide) (le_refl 100000) r' r
      (a := U) (b := x * y) (fun e => hc e.symm)
    norm_num only [Nat.cast_ofNat] at H
    have hu : shift X U ≤ E / 10 ^ 16 := by linarith [le_of_max_le_left H]
    have hw : shift X (x * y) ≤ E / 2 := by linarith [le_of_max_le_right H]
    obtain ⟨hx, hy⟩ := small_inputs v h ac rig hd ha he r hne hu
    have ht' : 1000 * δ ≤ E := by linarith
    have hx' : shift X x ≤ E / 10 := by linarith
    have hy' : shift X y ≤ E / 10 := by linarith
    have h₁ := p.high v h hd ht' hy'
    have h₂ := p.swap.high v h hd ht' hx'
    have h₃ := p.seam v h hd ht' hx' hy'
    have h₄ := p.swap.seam v h hd ht' hy' hx'
    have hj := h₃.jump h h₄ (by linarith) (by linarith)
    unfold Seam at h₃
    linarith [jump_le_shift h (x * y) o]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
