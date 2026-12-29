/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Orbit
import Mathlib.Tactic.Linarith

/-! # Quantitative separation of run length ratios -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ E L M A s t s' t' : ℝ} {x y z g a b : G} {o : X} {k j : ℕ}

/-- A multiplier `k` from two to eight with `t` within `s / 100` of `k * s`. -/
@[expose] public def Ratio (k : ℕ) (s t : ℝ) : Prop :=
  2 ≤ k ∧ k ≤ 8 ∧ k * s - s / 100 ≤ t ∧ t ≤ k * s + s / 100

private theorem ratio_order (p : Ratio k s t) (hs : 0 ≤ s) : s ≤ t ∧ t ≤ 9 * s := by
  obtain ⟨hk, hk', h₁, h₂⟩ := p
  have hh : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (k : ℝ) ≤ 8 := by exact_mod_cast hk'
  constructor <;> linarith [mul_le_mul_of_nonneg_right hh hs, mul_le_mul_of_nonneg_right hh' hs]

private theorem ratio_le (p : Ratio k s t) (q : Ratio j s' t') (hL : 0 ≤ L)
    (hs : 10 ^ 10 * L < s) (hs' : s' ≤ s + 10 ^ 8 * L) (ht : t ≤ t' + 10 ^ 8 * L) : k ≤ j := by
  by_contra! hn
  have h₁ : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hn
  have h₂ : (j : ℝ) ≤ 8 := by exact_mod_cast q.2.1
  have h₃ := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show (0 : ℝ) ≤ 10 ^ 8 * L by positivity)
  linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ s by linarith), p.2.2.1, q.2.2.2]

/-- Equality of the ratio labels of two commuting tracks with sufficiently long short runs
under the mover, centraliser and scale hypotheses below. -/
public theorem ratio_eq {S T : Set X} (p : Track a L s t S) (q : Track b L s' t' T)
    (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ac : Movers G X A)
    (ct : RigidCentre G) (ha : 0 ≤ A) (hA : A ≤ L) (hl : δ ≤ L) (hc : Commute a b)
    (hs : 10 ^ 10 * L < s) (hs' : 10 ^ 10 * L < s') (hp : Ratio k s t) (hq : Ratio j s' t') :
    k = j := by
  exact le_antisymm
    (ratio_le hp hq (by linarith) hs (p.short_le q v h hd ac ct ha hA hl hc)
      (p.long_le q v h hd ac ct ha hA hl hc))
    (ratio_le hq hp (by linarith) hs' (q.short_le p v h hd ac ct ha hA hl hc.symm)
      (q.long_le p v h hd ac ct ha hA hl hc.symm))

omit [IsIsometricSMul G X] in
private theorem enlarge (p : TwoRuns a b o L) (hm : L ≤ M) (ha : 1000000 * M ≤ mv a o)
    (hb : 1000000 * M ≤ mv b o) : TwoRuns a b o M := by
  obtain ⟨h₁, h₂, _, _, r, s, hne, hr, hr', hs, hs'⟩ := p
  unfold Seam at *
  exact ⟨by unfold Seam; linarith, by unfold Seam; linarith, ha, hb, r, s, hne, hr.trans hm,
    hr'.trans hm, hs.trans hm, hs'.trans hm⟩

private theorem run_bounds (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (he : 10 ^ 150 * δ ≤ E) (hg : E / 10 ^ 6 ≤ shift X g)
    (hu : mv g o ≤ 10 ^ 102 * E) (ha : mv a o ≤ 10 ^ 161 * E)
    {m : ℕ} (hm : (10 ^ 220 : ℕ) ≤ m) (hm' : m ≤ 10 ^ 220 * 8) :
    10 ^ 210 * E ≤ mv (g ^ m * a) o ∧
    m * shift X g - 10 ^ 165 * E ≤ mv (g ^ m * a) o ∧
    mv (g ^ m * a) o ≤ m * shift X g + 10 ^ 165 * E := by
  have hm₁ : (10 : ℝ) ^ 220 ≤ m := by exact_mod_cast hm
  have hm₂ : (m : ℝ) ≤ 10 ^ 220 * 8 := by exact_mod_cast hm'
  have hp : 1 ≤ m := le_trans (by decide : 1 ≤ (10 ^ 220 : ℕ)) hm
  have h₁ := step_lower v h hd (g := g) (by linarith) o a hp
  have h₂ := mul_le_mul_of_nonneg_right hm₂ h.nonneg
  have h₃ := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ shift X g by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  have h₄ := orbit_upper v h hd g o (m - 1)
  rw [Nat.sub_add_cancel hp, Nat.cast_sub hp, Nat.cast_one] at h₄
  linarith [mv_mul (g ^ m) a o]

/-- Quantitative data for both cyclic readings of a marker. -/
public structure RunData (a b : G) (o : X) (E : ℝ) (k : ℕ) : Prop where
  /-- The two runs satisfy the criterion in the given order. -/
  first : TwoRuns a b o (10000 * (10 ^ 161 * E))
  /-- The two runs satisfy the criterion in the reverse order. -/
  second : TwoRuns b a o (10000 * (10 ^ 161 * E))
  /-- The first move is at least `10 ^ 210 * E`. -/
  lower : 10 ^ 210 * E ≤ mv a o
  /-- The two moves satisfy the ratio test with label `k`. -/
  ratio : Ratio k (mv a o) (mv b o)

private theorem ratio_error {u t r E k : ℝ} (hp : 0 ≤ E) (hk : 0 ≤ k) (hk' : k ≤ 8)
    (hl : 10 ^ 210 * E ≤ u) (h₄ : r - 10 ^ 165 * E ≤ u) (h₅ : u ≤ r + 10 ^ 165 * E)
    (h₆ : k * r - 10 ^ 165 * E ≤ t) (h₇ : t ≤ k * r + 10 ^ 165 * E) :
    k * u - u / 100 ≤ t ∧ t ≤ k * u + u / 100 := by
  have H := mul_le_mul_of_nonneg_right hk' hp
  have H₁ := mul_le_mul_of_nonneg_left h₄ hk
  have H₂ := mul_le_mul_of_nonneg_left h₅ hk
  constructor <;> linarith

/-- Both cyclic readings and the displacement ratio for a controlled marker under the stated
action, scale, ratio and tail hypotheses. -/
public theorem run_data (p : Controlled x y o E) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (ac : Movers G X A) (rig : ConjRigid G)
    (hd : 1 ≤ δ) (ha : 0 ≤ A) (he : 10 ^ 150 * (δ + A + 1) ≤ E)
    (hy : mv y o ≤ E) (hk : 2 ≤ k) (hk' : k ≤ 8) (ht : z = 1 ∨ z = y) :
    RunData (block x y ^ (10 ^ 220 : ℕ) * spacer x y)
      (block x y ^ ((10 ^ 220 : ℕ) * k) * ((spacer x y)⁻¹ * z)) o E k := by
  have hu := p.upper
  have hs := p.spacer_bound
  have h₁ : mv z o ≤ E := by
    rcases ht with e | e
    · rw [e, mv, one_smul, dist_self]; linarith
    · rwa [e]
  have h₂ : mv ((spacer x y)⁻¹ * z) o ≤ 10 ^ 161 * E := by
    have H := mv_mul (spacer x y)⁻¹ z o
    rw [mv_inv] at H
    linarith
  have h₃ : ¬ Commute (block x y) ((spacer x y)⁻¹ * z) := by
    rcases ht with e | e
    · rw [e, mul_one]
      exact fun hf => p.first (by simpa using hf.inv_right)
    · rw [e]; exact p.second
  have hem : 10 ^ 150 * δ ≤ E := by linarith
  have hs₁ : mv (spacer x y) o ≤ 10 ^ 161 * E := by linarith
  obtain ⟨hl, h₄, h₅⟩ := run_bounds v h hd hem p.lower hu hs₁ (le_refl (10 ^ 220)) (by decide)
  obtain ⟨hl', h₆, h₇⟩ := run_bounds v h hd hem p.lower hu h₂
    (Nat.le_mul_of_pos_right _ (show 0 < k by omega)) (Nat.mul_le_mul_left _ hk')
  refine ⟨p.runs v h ac rig hd ha he hy (by omega) ht, ?_, hl, hk, hk', ?_⟩
  · exact two_runs v h ac rig hd ha (by linarith) (by linarith) (by linarith) h₂ hs₁ h₃ p.first _ _
      (hl'.trans' (by linarith)) (hl.trans' (by linarith))
  · rw [Nat.cast_mul, mul_comm _ (k : ℝ), mul_assoc (k : ℝ)] at h₆ h₇
    exact ratio_error (by linarith) (Nat.cast_nonneg k) (by exact_mod_cast hk') hl h₄ h₅ h₆ h₇

/-- Track on the two corner orbits from run data and the stated vertex, hyperbolicity and
common-scale conditions. -/
public theorem RunData.track (p : RunData a b o E k) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (hl : δ ≤ L)
    (hm : 10000 * (10 ^ 161 * E) ≤ L) (hs : 10 ^ 10 * L < mv a o) :
    Track (a * b) L (mv a o) (mv b o) (corners (a * b) o (a • o)) := by
  have ht := (ratio_order p.ratio (mv_nonneg _ _)).1
  exact track_of_pair v h hd hl (enlarge p.first hm (by linarith) (by linarith))
    (enlarge p.second hm (by linarith) (by linarith)) (by linarith) ht

/-- Lower shift bound for a nonidentity element commuting with a two-run product under the
stated action and large-energy hypotheses. -/
public theorem RunData.size (p : RunData a b o E k) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ac : Movers G X A) (ct : RigidCentre G)
    (he : 10 ^ 150 * (δ + A + 1) ≤ E) (ha : 0 ≤ A)
    (hc : Commute (a * b) g) (hg : g ≠ 1) : mv a o ≤ 110 * shift X g := by
  have H := p.first.min_run v h ac ct hd (by linarith) (by linarith) hg hc
  rwa [min_eq_left (ratio_order p.ratio (mv_nonneg _ _)).1] at H

/-- With run data and an isometric action, the product shift is at most ten first moves. -/
public theorem RunData.shift_bound (p : RunData a b o E k) : shift X (a * b) ≤ 10 * mv a o := by
  linarith [shift_le (a * b) o, mv_mul a b o, (ratio_order p.ratio (mv_nonneg _ _)).2]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
