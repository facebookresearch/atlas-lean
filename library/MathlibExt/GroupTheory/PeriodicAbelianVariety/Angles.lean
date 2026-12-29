/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Translate
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Windmill
import Mathlib.Tactic.Linarith

/-! # Large turns at cone peaks -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Metric Node Spin

variable {X I G : Type} [MetricSpace X] {M : Mesh X I} [Group G] [MulAction G X] [MulAction G I]
  [Preserves G M] [IsIsometricSMul G X] {δ : ℝ}

/-- Overlap bound after a translation fixing the index, under the stated hyperbolicity, depth,
horizontal displacement and initial overlap bounds. -/
public theorem angle (hyp : IsDeltaHyperbolic M.Node δ) (hd : 1 ≤ δ)
    (hr : 100 * δ ≤ M.depth) (i : I) (a b : M.Node) (g : G) (hg : g • i = i)
    (long : ∀ x : X, 4 * δ * 2 ^ M.depth < mv g x)
    (h : 100 * δ ≤ gromovProduct (peak i) a b) :
    gromovProduct (peak i) a (g • b) ≤ 20 * δ := by
  by_contra! he
  let o : M.Node := peak i
  have hf : g • o = o := by simp [o, hg]
  have hp : 20 * δ - δ ≤ gromovProduct o b (g • b) :=
    fork hyp (by rw [gromovProduct_comm]; linarith : 20 * δ ≤ gromovProduct o b a) he.le
  let n := ⌈12 * δ⌉₊
  have hn : 12 * δ ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) < 12 * δ + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨p, h₁, h₂⟩ := M.cuts.cut o b n (by
    linarith [gromovProduct_le_dist_left o b (g • b)])
  have e₁ : gromovProduct o p b = n := by rw [gromovProduct_eq]; linarith
  have e₂ : gromovProduct o (g • b) (g • p) = n := by
    rw [← hf, translated, gromovProduct_comm, e₁]
  have e₃ := fork hyp e₁.ge (show (n : ℝ) ≤ gromovProduct o b (g • b) by linarith)
  have e₄ := fork hyp e₃ (show (n : ℝ) - δ ≤ gromovProduct o (g • b) (g • p) by linarith)
  have e₅ : dist o (g • p) = n := by rw [← hf, dist_smul, h₁]
  rw [gromovProduct_eq] at e₄
  have hm : dist p (g • p) ≤ 4 * δ := by linarith
  have ht : tag p = some i := (same_tag (a := o) (b := p) (by
    rw [h₁, show level o = M.depth + (1 : ℝ) from peak_level i]; linarith)).symm
  have hh : dist p o = M.depth + (1 : ℝ) - level p := to_peak ht
  have h₀ : level p + dist p (g • p) ≤ M.depth := by linarith [dist_comm o p]
  have H := shadow_radius (le_refl M.depth) h₀
  rw [smul_shadow _ (by linarith [dist_nonneg (x := p) (y := g • p)])] at H
  exact not_le.mpr (long (shadow p)) (H.trans (mul_le_mul_of_nonneg_right hm (by positivity)))

/-- Rotation data given on the base, before the cone construction. -/
public structure Turns (G : Type) [Group G] [MulAction G X] [MulAction G I]
    (M : Mesh X I) (δ : ℝ) where
  /-- Rotation subgroup at each index. -/
  R : I → Subgroup G
  /-- Each rotation group contains a nonidentity element. -/
  large (i : I) : ∃ r ∈ R i, r ≠ 1
  /-- Each rotation fixes its index. -/
  fixed (i : I) (g : G) : g ∈ R i → g • i = i
  /-- Conjugation transports rotations to the group at the translated index. -/
  conjugate (i : I) (g r : G) : r ∈ R i → g * r * g⁻¹ ∈ R (g • i)
  /-- Each nonidentity rotation moves every base point by more than `4 * δ * 2 ^ M.depth`. -/
  long (i : I) (g : G) : g ∈ R i → g ≠ 1 → ∀ x : X, 4 * δ * 2 ^ M.depth < mv g x

namespace Turns

/-- Rotation family on a δ-hyperbolic cone graph from base turns with `1 ≤ δ` and depth at
least `1000000 * δ`. -/
@[expose] public def family (T : Turns G M δ) (hyp : IsDeltaHyperbolic M.Node δ) (hd : 1 ≤ δ)
    (hr : 1000000 * δ ≤ M.depth) : Family G M.Node δ where
  poles := Set.range peak
  rot a := match a with
    | peak i => T.R i
    | _ => ⊥
  hyp := hyp
  pos := hd
  perm := by rintro g _ ⟨i, rfl⟩; exact ⟨g • i, (smul_peak g i).symm⟩
  conjugate := by rintro _ g r ⟨i, rfl⟩ h; rw [smul_peak]; exact T.conjugate i g r h
  fixed := by rintro _ g ⟨i, rfl⟩ h; rw [smul_peak, T.fixed i g h]
  large := by rintro _ ⟨i, rfl⟩; exact T.large i
  apart := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
    have he : i ≠ j := fun e => h (by rw [e])
    linarith [separated M he]
  turn := by
    rintro _ a b g ⟨i, rfl⟩ h hn
    exact angle hyp hd (by linarith) i a b g (T.fixed _ _ h) (T.long i g h hn)

end Turns

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
