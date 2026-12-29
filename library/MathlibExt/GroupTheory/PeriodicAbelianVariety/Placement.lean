/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Compare
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Lift
import Mathlib.Tactic.Linarith

/-! # Power displacement and placement of commuting values -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- One fixed power moves uniformly far for every element of infinite order. -/
@[expose] public def Drift (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X]
    (δ : ℝ) (m : ℕ) : Prop := ∀ g : G, ¬ IsOfFinOrder g → 20 * δ < shift X (g ^ m)

variable {G H X Y : Type*} [Group G] [Group H] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction H Y] [IsIsometricSMul G X] [IsIsometricSMul H Y]
  {δ B R : ℝ} {m : ℕ} {x y : X} {f g : G}

/-- Drift in a hyperbolic vertex quotient from the high-point torsion and low-point power
tests under the projection and scale hypotheses below. -/
public theorem Projection.drift [Nonempty Y] {φ : G →* H} {π : X → Y} {ht : Y → ℝ}
    (p : Projection φ π ht B) (surj : Function.Surjective π) (v : VertexMetric Y)
    (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ) (hB : 50 * δ ≤ B) (hm : 1 ≤ m)
    (high : ∀ (a : H) (z : Y), 50 * δ < ht z → mv a z ≤ 50 * δ → IsOfFinOrder a)
    (short : ∀ (a : G) (z : X), ht (π z) ≤ 50 * δ → mv (a ^ m) z ≤ 50 * δ →
      IsOfFinOrder (φ a)) : Drift H Y δ m := by
  intro a ha
  by_contra! h₁
  obtain ⟨z, hz⟩ := min_vertex v (a ^ m)
  obtain ⟨u, hu⟩ := exists_orbit_centre v h a z m
  have h₂ (j : ℕ) (hj : j ≤ m) : dist u (a ^ j • u) ≤ 50 * δ := by
    have H := hu j hj
    unfold mv at hz
    linarith
  have h₃ : mv a u ≤ 50 * δ := by simpa [mv] using h₂ 1 hm
  have h₄ : ht u ≤ 50 * δ := le_of_not_gt fun e => ha (high a u e h₃)
  obtain ⟨t, rfl⟩ := surj u
  obtain ⟨b, rfl, hb⟩ := p.representative t a
  have h₅ : ht (π t) ≤ B + 1 := by linarith
  have h₆ : dist t (b • t) ≤ B := hb.le.trans (h₃.trans hB)
  have h₇ := p.lift_powers h₅ h₆ (n := m) (fun i hi => (h₂ i hi).trans hB) m le_rfl
  obtain ⟨c, hc, hc'⟩ := p.representative t (φ b ^ m)
  have hu' := hc'.le.trans (h₂ m le_rfl)
  have he := p.unique (g := b ^ m) (h := c) h₅ (by rw [map_pow, hc]) (by linarith)
  exact ha (short b t h₄ (by rw [he]; exact hu'))

omit [IsIsometricSMul G X] in
private theorem nearest_power (v : VertexMetric X) (x y : X) (f : G) :
    ∃ i : ℤ, ∀ j : ℤ, dist y (f ^ i • x) ≤ dist y (f ^ j • x) := by
  classical
  let P (n : ℕ) := ∃ i : ℤ, dist y (f ^ i • x) = n
  have hP : ∃ n, P n := by
    obtain ⟨n, hn⟩ := v.integer y (f ^ (0 : ℤ) • x)
    exact ⟨n, 0, hn⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hP
  refine ⟨i, fun j => ?_⟩
  obtain ⟨n, hn⟩ := v.integer y (f ^ j • x)
  rw [hi, hn]
  exact_mod_cast Nat.find_min' hP (show P n from ⟨j, hn⟩)

/-- Distance bound for moving the first of two origins without changing its value. -/
@[expose] public noncomputable def placeBound (m : ℕ) (δ R : ℝ) : ℝ :=
  let L := m * R + δ + 1
  ↑⌈100 * L⌉₊ * (m * R) + 54 * L

/-- Placement by a power of the first of two commuting infinite-order elements with bounded
moves on a δ-hyperbolic vertex space with drift and `1 ≤ δ`. -/
public theorem place (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (dr : Drift G X δ m) (hf : ¬ IsOfFinOrder f) (hg : ¬ IsOfFinOrder g)
    (hc : Commute f g) (hx : mv f x ≤ R) (hy : mv g y ≤ R) :
    ∃ a : G, a ∈ Subgroup.zpowers f ∧ dist y (a • x) ≤ placeBound m δ R := by
  have : Nonempty X := ⟨x⟩
  have hr := (mv_nonneg _ _).trans hx
  have h₀ := mul_nonneg (Nat.cast_nonneg m) hr
  let L := m * R + δ + 1
  have hL : δ ≤ L := by unfold L; linarith
  let n := ⌈100 * L⌉₊
  have hn : 100 * L ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : 1 ≤ n := by
    exact_mod_cast show (1 : ℝ) ≤ n by linarith
  let u := (f ^ m) ^ n
  have h₁ : 54 * L < shift X u := by
    have H := shift_power_lower v h hd (g := f ^ m) (by linarith [dr f hf]) hn'
    have H' := mul_le_mul_of_nonneg_left (dr f hf).le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have H'' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    unfold u
    linarith
  have h₂ := (mv_pow f x m).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg m))
  have h₃ := (mv_pow g y m).trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg m))
  have hus : shift X u ≤ (n : ℝ) * (m * R) :=
    (shift_le u x).trans ((mv_pow _ x n).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)))
  have hux : mv u x ≤ shift X u + 22 * L := by
    have H := mv_of_commute v h hd (dr f hf) ((Commute.refl (f ^ m)).pow_right n) x
    unfold L u
    linarith [dr f hf]
  have huy : mv u y ≤ shift X u + 22 * L := by
    have H := mv_of_commute v h hd (dr g hg) (((hc.symm.pow_left m).pow_right m).pow_right n) y
    unfold L u
    linarith [dr g hg]
  obtain ⟨i, hi⟩ := nearest_power v x y u
  have hu : u ∈ Subgroup.zpowers f :=
    Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers f) m) n
  refine ⟨u ^ i, Subgroup.zpow_mem _ hu i, ?_⟩
  have hh : mv u (u ^ i • x) = mv u x := by
    unfold mv
    rw [← mul_smul, ((Commute.refl u).zpow_right i).eq, mul_smul, dist_smul]
  have hw := near_side v h hd (f := u) (by linarith) hL huy (hh.le.trans hux)
  have h₄ := hi (1+i)
  have h₅ := hi (-1+i)
  rw [zpow_add, zpow_one, mul_smul] at h₄
  rw [zpow_add, zpow_neg, zpow_one, mul_smul] at h₅
  change dist y (u ^ i • x) ≤ (n : ℝ) * (m * R) + 54 * L
  rcases max_choice (dist y (u ^ i • x) - shift X u) (shift X u - dist y (u ^ i • x))
    with e | e <;> rw [e] at hw <;> linarith [le_min h₄ h₅, dist_nonneg (x := y) (y := u ^ i • x)]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
