/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Movement
import Mathlib.Tactic.Linarith

/-! # Displacement of centralising elements near a translation axis -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {g f : G}

private theorem forward_gap (h : IsDeltaHyperbolic X δ) {g : G} (o : X) {k : ℝ}
    (hk : 0 < k) (hs : mv g o + k + 2 * δ ≤ mv (g ^ 2) o) (n : ℕ) :
    gromovProduct o (g • o) (g ^ (n+1) • o) ≥ (mv g o + k) / 2 := by
  rw [gromovProduct_eq, pow_succ', mul_smul, dist_smul]
  have H := orbit_growth h g o hk hs n
  unfold mv at H ⊢
  rw [pow_succ', mul_smul] at H
  linarith

private theorem ray (h : IsDeltaHyperbolic X δ) {g : G} (o z : X) {k : ℝ}
    (hk : 0 < k) (hs : mv g o + k + 2 * δ ≤ mv (g ^ 2) o) {n : ℕ}
    (hn : dist o z ≤ n * k) :
    (mv g o + k) / 2 - δ ≤ gromovProduct o (g • o) (g ^ (n+1) • z) := by
  have h₁ := forward_gap h o hk hs n
  have h₂ : mv g o + n * k ≤ mv (g^(n+1)) o := by
    clear h₁ hn
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith [orbit_growth h g o hk hs (n+1)]
  have h₃ : (mv g o + k) / 2 ≤ gromovProduct o (g ^ (n+1) • o) (g ^ (n+1) • z) := by
    rw [gromovProduct_eq, dist_smul]
    have ht := dist_triangle o (g ^ (n+1) • z) (g ^ (n+1) • o)
    rw [dist_smul, dist_comm z o] at ht
    have hi : k ≤ mv g o := by simpa [mv] using orbit_growth h g o hk hs 0
    unfold mv at *
    linarith
  have H := h.four_point o (g • o) (g ^ (n+1) • o) (g ^ (n+1) • z)
  rcases min_choice (gromovProduct o (g • o) (g ^ (n+1) • o))
      (gromovProduct o (g ^ (n+1) • o) (g ^ (n+1) • z)) with e | e <;> rw [e] at H <;> linarith

private theorem commute_bound_aux (h : IsDeltaHyperbolic X δ) (o : X) {x y : X} {k : ℝ}
    (hk : 10 * δ < k) (hs : mv g o + k + 2 * δ ≤ mv (g ^ 2) o)
    (hx : (mv g o + k) / 2 - δ ≤ gromovProduct o (g • o) x)
    (hy : (mv g o + k) / 2 - δ ≤ gromovProduct o (g⁻¹ • o) y) :
    dist o x + dist o y ≤ dist x y + mv g o - k + 4 * δ := by
  have hg : gromovProduct o (g • o) (g⁻¹ • o) ≤ (mv g o - k) / 2 := by
    rw [gromovProduct_eq]
    have hh : dist (g • o) (g⁻¹ • o) = mv (g^2) o := by
      rw [← dist_smul g (g • o) (g⁻¹ • o), smul_inv_smul, ← mul_smul, ← sq, dist_comm]
      rfl
    rw [hh, show dist o (g⁻¹ • o) = mv g o from mv_inv g o]
    linarith [show dist o (g • o) = mv g o from rfl, h.nonneg]
  have H := h.four_point o (g • o) x (g⁻¹ • o)
  have K := h.four_point o x y (g⁻¹ • o)
  rw [show gromovProduct o y (g⁻¹ • o) = gromovProduct o (g⁻¹ • o) y from by
    simp [gromovProduct_eq, dist_comm y (g⁻¹ • o), add_comm]] at K
  have ht : gromovProduct o x y ≤ (mv g o - k) / 2 + 2 * δ := by
    rcases min_choice (gromovProduct o (g • o) x) (gromovProduct o x (g⁻¹ • o)) with e | e
    · rw [e] at H; linarith [h.nonneg]
    · rw [e] at H
      rcases min_choice (gromovProduct o x y) (gromovProduct o (g⁻¹ • o) y) with i | i <;>
        rw [i] at K <;> linarith [h.nonneg]
  rw [gromovProduct_eq] at ht
  linarith

/-- Displacement estimate for a commuting isometry at an orbit step with jump at least `k + 2
* δ`, for `10 * δ < k` in a δ-hyperbolic vertex space. -/
public theorem move_centralizer (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (o : X)
    (hc : Commute g f) {k : ℝ} (hk : 10 * δ < k)
    (hs : mv g o + k + 2 * δ ≤ mv (g ^ 2) o) :
    mv f o ≤ shift X f + mv g o - k + 6 * δ := by
  have : Nonempty X := ⟨o⟩
  obtain ⟨z, hz⟩ := min_vertex v f
  have hp : 0 < k := by linarith [h.nonneg]
  obtain ⟨n, hn⟩ := exists_nat_gt (dist o z / k)
  have hn' := ((div_lt_iff₀ hp).mp hn).le
  have ha := ray h o z hp hs hn'
  have hi : mv g⁻¹ o + k + 2 * δ ≤ mv (g⁻¹ ^ 2) o := by rw [inv_pow, mv_inv, mv_inv]; exact hs
  have hb := ray h o z hp hi hn'
  rw [mv_inv] at hb
  let x := g ^ (n+1) • z
  let y := g⁻¹ ^ (n+1) • z
  have hxy := commute_bound_aux h o hk hs ha hb
  have cm (a : G) (hh : Commute a f) : mv f (a • z) = shift X f := by
    unfold mv
    rw [← mul_smul, ← hh.eq, mul_smul, dist_smul]; exact hz
  have h₁ := dist_triangle x (f • x) (f • o)
  have h₂ := dist_triangle y (f • y) (f • o)
  rw [dist_smul, show dist x (f • x) = shift X f from cm _ (hc.pow_left _)] at h₁
  rw [dist_smul, show dist y (f • y) = shift X f from cm _ (hc.inv_left.pow_left _)] at h₂
  have H := cross_le h x o y (f • o)
  change dist o x + dist o y ≤ dist x y + mv g o - k + 4 * δ at hxy
  rcases max_choice (dist x o + dist y (f • o)) (dist x (f • o) + dist o y) with e | e <;>
    rw [e] at H <;> change dist o (f • o) ≤ _ <;> linarith [dist_comm o x, dist_comm o y]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
