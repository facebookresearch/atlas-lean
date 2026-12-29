/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Block
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! # Overlap and cancellation at turning points -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ A L : ℝ} {o p q : X} {g f u w : G}

/-- Overlap bound for two intervals with noncommuting endpoint movers under the hyperbolicity
and mover bounds below. -/
public theorem overlap_le (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (ac : Movers G X A) (ha : 0 ≤ A) (hl : 0 ≤ L) (hne : ¬ Commute g f)
    (hg : mv g o ≤ L) (hp : mv g p ≤ L) (hf : mv f o ≤ L) (hq : mv f q ≤ L) :
    gromovProduct o p q ≤ A + 100 * L + 1100 * δ := by
  by_contra! ht
  let n := ⌊A + 100 * L + 1100 * δ⌋₊
  have hn : (n : ℝ) ≤ A + 100 * L + 1100 * δ := Nat.floor_le (by linarith)
  have hn' : A + 100 * L + 1100 * δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₀ := hn.trans ht.le
  obtain ⟨z, hz, hz'⟩ := v.cut o p n (h₀.trans (gromovProduct_le_dist_left _ _ _))
  obtain ⟨y, hy, hy'⟩ := v.cut o q n (h₀.trans (gromovProduct_le_dist_right _ _ _))
  have h₁ : (n : ℝ) ≤ gromovProduct o z p := by rw [gromovProduct_eq]; linarith
  have h₂ : (n : ℝ) ≤ gromovProduct o q y := by
    rw [gromovProduct_eq, dist_comm q y]; linarith
  have h₃ : (n : ℝ) - δ ≤ gromovProduct o z q := by
    linarith [h.four_point o z p q, le_min h₁ h₀]
  have h₄ : (n : ℝ) - 2 * δ ≤ gromovProduct o z y := by
    linarith [h.four_point o z q y, le_min h₃ (show (n : ℝ) - δ ≤ gromovProduct o q y by linarith)]
  rw [gromovProduct_eq] at h₄
  have h₅ : mv g z ≤ L + 2 * δ := move_of_between h hz' g L hg hp
  have h₆ : mv f y ≤ L + 2 * δ := move_of_between h hy' f L hf hq
  exact hne (ac g f o z (L + 10 * δ) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith [mv_other f z y]))

/-- For an isometric action, the root’s displacement at the endpoint of a power with a suffix
is at most its original displacement plus twice that of the suffix. -/
public theorem root_end (o : X) (g u : G) (n : ℕ) :
    mv g ((g ^ n * u) • o) ≤ mv g o + 2 * mv u o := by
  have hj : mv g (g ^ n • o) = mv g o := by
    unfold mv
    rw [← mul_smul, ← pow_succ', pow_succ, mul_smul, dist_smul]
  have H := mv_other g ((g ^ n * u) • o) (g ^ n • o)
  have he : dist ((g ^ n * u) • o) (g ^ n • o) = mv u o := by
    rw [mul_smul, dist_smul, dist_comm]; rfl
  linarith

private theorem root_start (o : X) (g u : G) (n : ℕ) :
    mv (u⁻¹ * g * (u⁻¹)⁻¹) ((g ^ n * u)⁻¹ • o) = mv g o := by
  rw [mul_inv_rev, mul_smul, mv_conj]
  unfold mv
  rw [← mul_smul, (Commute.refl g |>.pow_right n |>.inv_right).eq, mul_smul, dist_smul]

/-- Cancellation estimate for two powers with short suffixes when the first suffix does not
commute with the root, under the action and scale hypotheses below. -/
public theorem block_seam (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (ac : Movers G X A) (rig : ConjRigid G) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (hg : mv g o ≤ L) (hu : mv u o ≤ L) (hw : mv w o ≤ L) (hne : ¬ Commute g u)
    (n m : ℕ) : Seam o (2 * A + 600 * L + 2200 * δ) (g ^ n * u) (g ^ m * w) := by
  have hne' : ¬ Commute (u⁻¹ * g * (u⁻¹)⁻¹) g := by
    intro hc
    apply hne
    simpa using (rig _ _ hc.symm).inv_right
  have H : mv (u⁻¹ * g * (u⁻¹)⁻¹) o ≤ 3 * L := by
    have hp := mv_other (u⁻¹ * g * (u⁻¹)⁻¹) o (u⁻¹ • o)
    rw [mv_conj] at hp
    change _ ≤ 2 * mv u⁻¹ o + _ at hp
    rw [mv_inv] at hp
    linarith
  rw [seam_iff]
  have h₁ := overlap_le v h hd ac ha (by linarith : 0 ≤ 3 * L) hne' H
    ((root_start o g u n).le.trans (by linarith)) (by linarith)
    ((root_end o g w m).trans (by linarith))
  linarith

/-- Displacement bound at a seam in a hyperbolic space from endpoint and cancellation bounds. -/
public theorem move_at_seam (h : IsDeltaHyperbolic X δ) {s : ℝ}
    (hs : Seam o s u w) (hg : mv g o ≤ L) (he : mv g ((u * w) • o) ≤ L) :
    mv g (u • o) ≤ L + s + 2 * δ := by
  have hj := cross_le h o (u • o) ((u * w) • o) (g • (u • o))
  have hm : dist (u • o) ((u * w) • o) = mv w o := by rw [mul_smul, dist_smul]; rfl
  have h₁ := dist_triangle o (g • o) (g • (u • o))
  rw [dist_smul] at h₁
  have h₂ := dist_triangle ((u * w) • o) (g • ((u * w) • o)) (g • (u • o))
  rw [dist_smul, dist_comm ((u * w) • o) (u • o), hm] at h₂
  rw [hm] at hj
  unfold Seam at hs
  unfold mv at *
  rcases max_choice (dist o (u • o) + dist ((u * w) • o) (g • (u • o)))
      (dist o (g • (u • o)) + dist o (w • o)) with e | e <;> rw [e] at hj <;> linarith

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
