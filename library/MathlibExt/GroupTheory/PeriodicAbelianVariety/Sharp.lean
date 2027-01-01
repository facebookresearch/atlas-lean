/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Detour
import Mathlib.Tactic.Linarith

/-! # A rotation forces one of four successive chords through its centre -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- For a nonidentity rotation `r` at a pole `s`, if `a = y` or `100 * δ ≤ gromovProduct s a
y`, one of any four successive chords from `a` to `r • y` passes through `s`. -/
@[expose] public def Spin.Family.Sharp {G Y : Type} [Group G] [MetricSpace Y] [MulAction G Y]
    {δ : ℝ} (F : Spin.Family G Y δ) : Prop :=
  ∀ s ∈ F.poles, ∀ r ∈ F.rot s, r ≠ 1 → ∀ a b c d y : Y,
    (a = y ∨ 100 * δ ≤ gromovProduct s a y) →
    dist a b = dist a s + dist s b ∨ dist b c = dist b s + dist s c ∨
    dist c d = dist c s + dist s d ∨ dist d (r • y) = dist d s + dist s (r • y)

namespace Mesh

open Node

variable {X I G : Type} [MetricSpace X] {M : Mesh X I} [Group G] [MulAction G X] [MulAction G I]
  [Preserves G M] [IsIsometricSMul G X] {δ : ℝ} {i : I}

private theorem cut_incoming (h : IsDeltaHyperbolic M.Node δ) (hd : 1 ≤ δ)
    (hr : 1000 * δ ≤ M.depth) {L : ℕ} (hl : 40 * δ ≤ L) (hl' : (L : ℝ) ≤ 41 * δ)
    (a y : M.Node) (he : a = y ∨ 100 * δ ≤ gromovProduct (peak i) a y) :
    ∃ p q, Ray (peak i) a p L ∧ Ray (peak i) y q L ∧
      dist (shadow p) (shadow q) ≤ 4 * δ * 2 ^ M.depth := by
  obtain ⟨p, hp⟩ := ray_exists (peak i) a L
  rcases he with rfl | he
  · refine ⟨p, p, hp, hp, ?_⟩
    rw [dist_self]; have : 0 < δ := by linarith
    positivity
  obtain ⟨q, hq⟩ := ray_exists (peak i) y L
  have ho : (L : ℝ) ≤ gromovProduct (peak i) a y := by linarith
  have eq := hp.length.trans (min_eq_left (ho.trans (gromovProduct_le_dist_left _ _ _)))
  have ht : tag p = some i := (same_tag (a := peak i) (b := p) (by
    rw [peak_level]; linarith)).symm
  have hh := to_peak ht
  rw [dist_comm] at hh
  have k := hp.matched hq h ho
  exact ⟨p, q, hp, hq, (shadow_radius (a := p) (b := q) (le_refl M.depth) (by linarith)).trans
    (mul_le_mul_of_nonneg_right k (by positivity))⟩

/-- The four-chord property for a rotation family under the stated hyperbolicity, depth and
lower displacement bounds on nonidentity rotations. -/
public theorem Turns.sharp (T : Turns G M δ) (hyp : IsDeltaHyperbolic M.Node δ) (hd : 1 ≤ δ)
    (hr : 1000000 * δ ≤ M.depth)
    (long : ∀ i, ∀ r ∈ T.R i, r ≠ 1 → ∀ x : X, 2000 * δ * 2 ^ M.depth < mv r x) :
    (T.family hyp hd hr).Sharp := by
  rintro _ ⟨i, rfl⟩ r hR hn a b c d y he
  change r ∈ T.R i at hR
  by_contra! bad
  obtain ⟨e₁, e₂, e₃, e₄⟩ := bad
  have hf : r • peak (M := M) i = peak i := by rw [smul_peak, T.fixed i r hR]
  have hy : y ≠ peak i := by intro e; apply e₄; rw [e, hf, dist_self, add_zero]
  let L := ⌈40 * δ⌉₊
  have hl : 40 * δ ≤ (L : ℝ) := Nat.le_ceil _
  have hl' : (L : ℝ) ≤ 41 * δ := by
    have h₀ : (L : ℝ) < 40 * δ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hdepth : 1000 * δ ≤ M.depth := by linarith
  obtain ⟨p, q, hp, hq, eq⟩ := cut_incoming hyp hd hdepth hl hl' a y he
  have ht := hq.low hy (by exact_mod_cast (show (1 : ℝ) ≤ L by linarith))
    (by exact_mod_cast (show (L : ℝ) ≤ M.depth by linarith))
  have hq' : Ray (peak i) (r • y) (r • q) L := by
    constructor
    · rw [← hf, dist_smul, dist_smul, dist_smul]; exact hq.chord
    · rw [← hf, dist_smul, dist_smul]; exact hq.length
  obtain ⟨u, hu⟩ := ray_exists (peak i) b L
  obtain ⟨v, hv⟩ := ray_exists (peak i) c L
  obtain ⟨w, hw⟩ := ray_exists (peak i) d L
  have H₁ := hp.angular hu hyp hd hdepth hl hl' e₁
  have H₂ := hu.angular hv hyp hd hdepth hl hl' e₂
  have H₃ := hv.angular hw hyp hd hdepth hl hl' e₃
  have H₄ := hw.angular hq' hyp hd hdepth hl hl' e₄
  have H := long i r hR hn (shadow q)
  unfold mv at H
  rw [← smul_shadow r ht] at H
  have hn₀ : 0 ≤ δ * 2 ^ M.depth := mul_nonneg (by linarith) (by positivity)
  linarith [dist_triangle (shadow q) (shadow p) (shadow (r • q)), dist_comm (shadow p) (shadow q),
    dist_triangle (shadow p) (shadow u) (shadow (r • q)),
    dist_triangle (shadow u) (shadow v) (shadow (r • q)),
    dist_triangle (shadow v) (shadow w) (shadow (r • q))]

end Mesh

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
