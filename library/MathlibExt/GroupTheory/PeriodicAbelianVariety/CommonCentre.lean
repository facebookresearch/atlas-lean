/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Scene
import Mathlib.Tactic.Linarith

/-! # Centres for commuting pairs of finite order -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {a b : G} {x : X}

/-- A common displacement bound for every power of an element. -/
@[expose] public def Centred (δ : ℝ) (g : G) (x : X) : Prop := ∀ i : ℕ, mv (g ^ i) x ≤ 10 * δ

private theorem radius_orbit (u : G) (x : X) (hu : IsOfFinOrder u) (i : ℕ) :
    mv (u ^ i) x ≤ orderOf u * mv u x := by
  have he : u ^ (i % orderOf u) = u ^ i := by
    rw [pow_eq_pow_iff_modEq]
    exact Nat.mod_modEq _ _
  rw [← he]
  exact (mv_pow u x _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_lt _ hu.orderOf_pos).le) (mv_nonneg _ _))

private theorem step_back (u : G) (hu : IsOfFinOrder u) (j i : ℕ) :
    ∃ k : ℕ, u ^ j * u ^ k = u ^ i := by
  refine ⟨orderOf u * j - j + i, ?_⟩
  have he : j ≤ orderOf u * j := Nat.le_mul_of_pos_left _ hu.orderOf_pos
  rw [← pow_add, ← add_assoc, Nat.add_sub_of_le he, pow_add, pow_mul, pow_orderOf_eq_one,
    one_pow, one_mul]

private theorem radius_centred (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    {S : Set X} (hs : S.Nonempty) {r : ℕ} (hr : ∀ y ∈ S, dist x y ≤ r)
    (hmin : ∀ m : ℕ, m < r → ¬ ∃ z : X, ∀ y ∈ S, dist z y ≤ m)
    (ha : ∀ i : ℕ, ∀ y ∈ S, ∃ z ∈ S, a ^ i • z = y) : Centred δ a x := by
  intro i
  by_contra! hm
  unfold mv at hm
  obtain ⟨z, hz⟩ := radius_le v h (r := r) (b := 0) le_rfl
    (show 2 * 0 + 4 * δ + 6 < dist x (a ^ i • x) by linarith)
  have hnew : ∀ y ∈ S, dist z y ≤ (r : ℝ) - 1 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := ha i y hy
    exact hz _ (hr _ hy) (by rw [dist_smul, add_zero]; exact hr _ hw)
  obtain ⟨y, hy⟩ := hs
  have hr' : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith [hnew y hy, dist_nonneg (x := z) (y := y)]
    exact_mod_cast this
  apply hmin (r-1) (by omega)
  exact ⟨z, fun w hw => by rw [Nat.cast_sub hr', Nat.cast_one]; exact hnew _ hw⟩

/-- A common centre for two commuting finite-order elements acting isometrically on a nonempty
δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem common_centre (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (o : X) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (hc : Commute a b) :
    ∃ z : X, Centred δ a z ∧ Centred δ b z := by
  classical
  let S := {y : X | ∃ i j : ℕ, (a ^ i * b ^ j) • o = y}
  have hs : S.Nonempty := ⟨_, 0, 0, rfl⟩
  let good (r : ℕ) := ∃ z : X, ∀ y ∈ S, dist z y ≤ r
  have hex : ∃ r, good r := by
    obtain ⟨r, hr⟩ := exists_nat_ge (orderOf a * mv a o + orderOf b * mv b o)
    refine ⟨r, o, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    exact (mv_mul (a^i) (b^j) o).trans ((add_le_add (radius_orbit a o ha i)
      (radius_orbit b o hb j)).trans hr)
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin (m : ℕ) (hm : m < Nat.find hex) : ¬ good m := Nat.find_min hex hm
  refine ⟨x, radius_centred v h hd hs hx hmin ?_, radius_centred v h hd hs hx hmin ?_⟩
  · rintro i _ ⟨j, k, rfl⟩
    obtain ⟨l, hl⟩ := step_back a ha i j
    exact ⟨_, ⟨l, k, rfl⟩, by rw [← mul_smul, ← mul_assoc, hl]⟩
  · rintro i _ ⟨j, k, rfl⟩
    obtain ⟨l, hl⟩ := step_back b hb i k
    exact ⟨_, ⟨j, l, rfl⟩, by rw [← mul_smul, ← mul_assoc,
      ((hc.symm.pow_left i).pow_right j).eq, mul_assoc, hl]⟩

/-- Conjugation carries a centre to a centre in an isometric action. -/
private theorem Centred.conj (p : Centred δ a x) (g : G) : Centred δ (g * a * g⁻¹) (g • x) := by
  intro i
  rw [conj_pow, mv_conj]
  exact p i

omit [IsIsometricSMul G X] in
/-- One step at a common centre satisfies the same bound as all powers. -/
public theorem Centred.one (p : Centred δ a x) : mv a x ≤ 10 * δ := by simpa using p 1

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
