/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Ratio
import Mathlib.Tactic.Linarith

/-! # Separation for marker values from different pairs -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E E' A : ℝ} {x y z x' y' z' a b c d : G} {o o' : X} {k j : ℕ}

/-- Marker movement bound from the input bounds for `k ≤ 8` and tail `1` or `y`. -/
public theorem marker_upper (px : mv x o ≤ E) (py : mv y o ≤ E) (hk : k ≤ 8)
    (hz : z = 1 ∨ z = y) : mv (marker x y k z) o ≤ 10 ^ 330 * E := by
  have hu := anchor_upper px py
  have hx := turn_upper hu px
  have hy := turn_upper hu py
  have h₁ := mv_pow (turn (anchor x y) x) o (10 ^ 65)
  have h₂ := mv_pow (turn (anchor x y) y) o 100000
  have h₃ := mv_pow (anchor x y) o (10 ^ 130)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h₁ h₃
  rw [Nat.cast_ofNat] at h₂
  have he : 0 ≤ E := (mv_nonneg x o).trans px
  have hb : mv (block x y) o ≤ 10 ^ 102 * E := by
    unfold block
    apply (mv_mul _ _ _).trans
    linarith
  have hs : mv (spacer x y) o ≤ 10 ^ 160 * E := by unfold spacer; linarith
  have ht : mv z o ≤ E := by
    rcases hz with e | e
    · rw [e, mv, one_smul, dist_self]; exact he
    · rw [e]; exact py
  have h₄ := mv_pow (block x y) o (10 ^ 220)
  have h₅ := mv_pow (block x y) o (10 ^ 220 * k)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h₄
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h₅
  have h₆ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 8 by exact_mod_cast hk)
    (mv_nonneg (block x y) o)
  unfold marker
  apply (mv_mul _ _ _).trans
  apply le_trans (add_le_add (mv_mul _ _ _) (mv_mul _ _ _))
  have h₇ := mv_mul (spacer x y)⁻¹ z o
  rw [mv_inv] at h₇
  rw [show (330 : ℕ) = 165 + 165 by decide, pow_add (10 : ℝ)]
  rw [mul_assoc (10 ^ 220 : ℝ)] at h₅
  have H := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ (10 : ℝ) ^ 220 by positivity)
  have H₁ := h₄.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have H₂ := h₅.trans H
  apply le_trans (add_le_add (add_le_add H₁ hs) (add_le_add H₂ (h₇.trans (add_le_add hs ht))))
  linarith only [hb, he]

omit [IsIsometricSMul G X] in
private theorem neither_zero (p : RunData a b o E k) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (he : 10 ^ 150 * (δ + A + 1) ≤ E) : a * b ≠ 1 := by
  intro heq
  have hp := p.first
  have hu := hp.longA
  have hw := hp.longB
  have hh := hp.ab
  unfold Seam at hh
  rw [heq, show mv (1 : G) o = 0 by simp [mv]] at hh
  linarith

private theorem two_tracks (p : RunData a b o E k) (q : RunData c d o' E' j)
    (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (he : 10 ^ 150 * (δ + A + 1) ≤ E) (he' : 10 ^ 150 * (δ + A + 1) ≤ E')
    (ac : Movers G X A) (ct : RigidCentre G) (hc : Commute (a * b) (c * d)) : k = j := by
  have h₁ := p.size v h hd ac ct he ha hc (neither_zero q hd ha he')
  have h₂ := q.size v h hd ac ct he' ha hc.symm (neither_zero p hd ha he)
  let L := (10000 * (10 ^ 161 * E)) + (10000 * (10 ^ 161 * E'))
  have hδ : δ ≤ L := by unfold L; linarith
  have hA : A ≤ L := by unfold L; linarith
  have h₃ : 10 ^ 10 * L < mv a o := by
    unfold L; linarith [p.lower, q.lower, p.shift_bound]
  have h₄ : 10 ^ 10 * L < mv c o' := by
    unfold L; linarith [p.lower, q.lower, q.shift_bound]
  have hp := p.track v h hd hδ (by unfold L; linarith) h₃
  have hq := q.track v h hd hδ (by unfold L; linarith) h₄
  exact ratio_eq hp hq v h hd ac ct ha hA hδ hc h₃ h₄ p.ratio q.ratio

/-- Ratio equality for commuting marker values on noncommuting pairs, the first of high energy
and the second nontrivial, under the stated action, reflection and parameter hypotheses. -/
public theorem marker_ratio (p : Balanced x y o E) (q : Balanced x' y' o' E')
    (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (ac : Movers G X A)
    (rig : ConjRigid G) (ct : RigidCentre G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (he : 10 ^ 500 * (δ + A + 1) ≤ E)
    (r : Reflects G 100000) (r' : Reflects G 1000000000000000000000000)
    (rn : Reflects G (10 ^ 65)) (rs : Reflects G (10 ^ 130))
    (hne : ¬ Commute x y) (hne' : ¬ Commute x' y')
    (hk : 2 ≤ k) (hk' : k ≤ 8) (hj : 2 ≤ j) (hj' : j ≤ 8)
    (hz : z = 1 ∨ z = y) (hz' : z' = 1 ∨ z' = y')
    (hm : marker x' y' j z' ≠ 1)
    (hc : Commute (marker x y k z) (marker x' y' j z')) : k = j := by
  rw [show (500 : ℕ) = 250 + 250 by decide, pow_add (10 : ℝ)] at he
  have hE : 10 ^ 150 * (δ + A + 1) ≤ E := by linarith
  have hu := controlled_of_balanced p v h ac rig ct hd ha hE r r' rn rs hne
  have hp := run_data hu v h ac rig hd ha hE p.right hk hk' hz
  have h₁ := hp.size v h hd ac ct hE ha hc hm
  have h₂ := (shift_le _ o').trans (marker_upper q.left q.right hj' hz')
  have hE' : 10 ^ 150 * (δ + A + 1) ≤ E' := by
    have h₃ := hp.lower.trans h₁
    rw [show (330 : ℕ) = 165 + 165 by decide, pow_add (10 : ℝ)] at h₂
    linarith only [he, h₃, h₂, hd, ha]
  have hu' := controlled_of_balanced q v h ac rig ct hd ha hE' r r' rn rs hne'
  have hq := run_data hu' v h ac rig hd ha hE' q.right hj hj' hz'
  exact two_tracks hp hq v h hd ha hE hE' ac ct hc

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
