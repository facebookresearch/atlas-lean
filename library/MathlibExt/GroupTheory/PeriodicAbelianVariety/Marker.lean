/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # Minimum displacement and centralisers of two-run words -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E A L : ℝ} {x y g a b : G} {o : X}

/-- Two long moves, with cancellation bounded in both orders and noncommuting labels moving
the respective endpoints little. -/
public structure TwoRuns (a b : G) (o : X) (L : ℝ) : Prop where
  /-- The cancellation bound for the product in the given order is `L`. -/
  ab : Seam o L a b
  /-- The cancellation bound for the reversed product is `L`. -/
  ba : Seam o L b a
  /-- The first move is at least `1000000 * L`. -/
  longA : 1000000 * L ≤ mv a o
  /-- The second move is at least `1000000 * L`. -/
  longB : 1000000 * L ≤ mv b o
  /-- Noncommuting labels move the endpoints of their respective runs by at most `L`. -/
  labels : ∃ r s : G, ¬ Commute r s ∧ mv r o ≤ L ∧ mv r (a • o) ≤ L ∧
    mv s (a • o) ≤ L ∧ mv s ((a * b) • o) ≤ L

/-- A lower bound for a positive power followed by an arbitrary factor, subtracting the
latter’s movement, for shift above `8 * δ` in a δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem step_lower (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (hg : 8 * δ < shift X g) (o : X) (u : G) {n : ℕ} (hn : 1 ≤ n) :
    n * (shift X g - 6 * δ) - mv u o ≤ mv (g ^ n * u) o := by
  have H := mv_mul (g ^ n * u) u⁻¹ o
  rw [mul_inv_cancel_right, mv_inv] at H
  linarith [lower_power v h hd hn g hg o, shift_le g o]

/-- Two-run criterion for sufficiently long powers with bounded suffixes not commuting with
the root, under the action and scale hypotheses below. -/
public theorem two_runs (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ) (ha : 0 ≤ A)
    (hδ : δ ≤ L) (hA : A ≤ L) (hg : mv g o ≤ L) (ha₁ : mv a o ≤ L) (hb₁ : mv b o ≤ L)
    (hga : ¬ Commute g a) (hgb : ¬ Commute g b) (n m : ℕ)
    (h₁ : 10 ^ 10 * L ≤ mv (g ^ n * a) o) (h₂ : 10 ^ 10 * L ≤ mv (g ^ m * b) o) :
    TwoRuns (g ^ n * a) (g ^ m * b) o (10000 * L) := by
  have hl : 0 ≤ L := by linarith
  have hp := block_seam v h hd ac rig ha hl hg ha₁ hb₁ hga n m
  have hq := block_seam v h hd ac rig ha hl hg hb₁ ha₁ hgb m n
  refine ⟨?_, ?_, by linarith, by linarith, ?_⟩
  · unfold Seam at *; linarith
  · unfold Seam at *; linarith
  · let u := g ^ n * a
    have he : ¬ Commute g (u * g * u⁻¹) := by
      intro hne
      have hh := ((Commute.refl g).pow_right n).inv_right.mul_right (rig g u hne)
      unfold u at hh
      rw [inv_mul_cancel_left] at hh
      exact hga hh
    refine ⟨g, u * g * u⁻¹, he, by linarith, ?_, ?_, ?_⟩
    · linarith [root_end o g a n]
    · rw [show g ^ n * a = u from rfl, mv_conj]; linarith
    · rw [show g ^ n * a = u from rfl, mul_smul u, mv_conj]
      linarith [root_end o g b m]

/-- Shift bounds for a two-run product in a δ-hyperbolic space with `1 ≤ δ ≤ L`. -/
public theorem TwoRuns.straight (p : TwoRuns a b o L) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (hl : δ ≤ L) :
    mv a o + mv b o - 8 * L ≤ shift X (a * b) ∧ mv (a * b) o ≤ shift X (a * b) + 7 * L := by
  have hs := p.ab
  have hj := p.ab.jump h p.ba (by linarith [p.longA]) (by linarith [p.longB])
  unfold Seam at hs
  constructor <;> linarith [jump_le_shift h (a * b) o]

/-- Lower shift bound for a nonidentity element commuting with a two-run product under the
mover, centraliser and scale hypotheses below. -/
public theorem TwoRuns.centralizer (p : TwoRuns a b o L) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (ct : RigidCentre G)
    (hd : 1 ≤ δ) (hl : δ ≤ L) (ha : A ≤ L) (hg : g ≠ 1) (hc : Commute (a * b) g) :
    1000 * L < shift X g := by
  by_contra! hf
  obtain ⟨hm, hj⟩ := p.straight h hd hl
  have h₀ := p.longA
  have h₁ := p.longB
  have he : mv g o ≤ 1020 * L := by
    linarith [mv_of_commute v h hd (by linarith : 20 * δ < shift X (a * b)) hc o]
  have he' : mv g ((a * b) • o) ≤ 1020 * L := by
    unfold mv
    rw [← mul_smul, ← hc.eq, mul_smul (a * b), dist_smul]
    exact he
  have hz := move_at_seam h p.ab he he'
  obtain ⟨r, s, hrs, hr, hr', hs, hs'⟩ := p.labels
  have hr₁ : Commute r g := by
    apply ac _ _ o (a • o) (1030 * L) (by change _ < mv a o; linarith) <;> linarith
  have hs₁ : Commute s g := by
    have hi : dist (a • o) ((a * b) • o) = mv b o := by rw [mul_smul, dist_smul]; rfl
    apply ac _ _ (a • o) ((a * b) • o) (1030 * L) (by linarith) <;> linarith
  exact hrs (ct r g s hg hr₁ hs₁.symm)

/-- The block word with exponent ratio `k`, a spacer and its inverse, and final factor `t`. -/
@[expose] public def marker (x y : G) (k : ℕ) (t : G) : G :=
  (block x y ^ (10 ^ 220 : ℕ) * spacer x y) *
    (block x y ^ ((10 ^ 220 : ℕ) * k) * ((spacer x y)⁻¹ * t))

/-- Two runs for controlled inputs with `k ≥ 1` and tail `1` or `y`, under the movement,
action and scale bounds below. -/
public theorem Controlled.runs (p : Controlled x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (hd : 1 ≤ δ) (ha : 0 ≤ A) (he : 10 ^ 150 * (δ + A + 1) ≤ E)
    (hy : mv y o ≤ E) {k : ℕ} (hk : 1 ≤ k) {t : G} (ht : t = 1 ∨ t = y) :
    TwoRuns (block x y ^ (10 ^ 220 : ℕ) * spacer x y)
      (block x y ^ ((10 ^ 220 : ℕ) * k) * ((spacer x y)⁻¹ * t)) o (10000 * (10 ^ 161 * E)) := by
  have hg := p.lower
  have hu := p.upper
  have hs := p.spacer_bound
  have h₁ : mv t o ≤ E := by
    rcases ht with e | e
    · rw [e, mv, one_smul, dist_self]; linarith
    · rwa [e]
  have h₂ : mv ((spacer x y)⁻¹ * t) o ≤ 10 ^ 161 * E := by
    have H := mv_mul (spacer x y)⁻¹ t o
    rw [mv_inv] at H
    linarith
  have h₃ : ¬ Commute (block x y) ((spacer x y)⁻¹ * t) := by
    rcases ht with rfl | rfl
    · rw [mul_one]
      exact fun hf => p.first (by simpa using hf.inv_right)
    · exact p.second
  refine two_runs v h ac rig hd ha (by linarith) (by linarith) (by linarith) (by linarith)
    h₂ p.first h₃ _ _ ?_ ?_
  · have H := step_lower v h hd (g := block x y) (by linarith) o (spacer x y)
      (by decide : 1 ≤ (10 ^ 220 : ℕ))
    rw [Nat.cast_pow, Nat.cast_ofNat] at H
    linarith
  · have hn : (10 ^ 220 : ℕ) ≤ 10 ^ 220 * k := Nat.le_mul_of_pos_right _ hk
    apply le_trans _ (step_lower v h hd (g := block x y) (by linarith) _ _
      (le_trans (by decide : 1 ≤ (10 ^ 220 : ℕ)) hn))
    have H := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn)
      (show 0 ≤ shift X (block x y) - 6 * δ by linarith)
    rw [Nat.cast_pow, Nat.cast_ofNat] at H
    exact le_sub_iff_add_le.mpr (le_trans (by linarith) H)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
