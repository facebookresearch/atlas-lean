/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Axis
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic
public import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Order.Lattice

/-!
# Hyperbolic pseudometrics with overlap and torsion bounds
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

-- The normalized four-point and geodesic errors are 2 and 1. The displacement
-- threshold for overlap and torsion is ten times the shortness threshold.
structure Stage (n : ℕ) (L Δ τ : ℝ) {Γ : Type*} [Group Γ] (d : Γ → Γ → ℝ) : Prop where
  lhyp : LHyp d 2
  geo : ∀ (x y : Γ) (t : ℝ), 0 ≤ t → t ≤ d x y → ∃ m, |d x m - t| ≤ 1 ∧
    d x m + d m y ≤ d x y + 1
  unbounded : ∀ R : ℝ, ∃ g : Γ, R < d 1 g
  nonab : ∃ a b : Γ, d 1 a ≤ 1 ∧ d 1 b ≤ 1 ∧ ¬ Commute a b
  lox : ∀ h : Γ, h ^ n = 1 ∨ ∀ (q : Γ) (m : ℕ), τ * m ≤ d q (h ^ m * q)
  overlap : ∀ g h x y : Γ, d x (g * x) ≤ 10 * L → d y (g * y) ≤ 10 * L → d x (h * x) ≤ 10 * L →
    d y (h * y) ≤ 10 * L → Δ ≤ d x y → Commute g h
  torsion : ∀ u x y : Γ, u ^ n = 1 → d x (u * x) ≤ 10 * L → d y (u * y) ≤ 10 * L → Δ ≤ d x y →
    u = 1

-- Separation of scales and the bound used to find axis points.
structure Const (n : ℕ) (L Δ τ : ℝ) : Prop where
  odd : Odd n
  L_ge : 10000 ≤ L
  Δ_ge : 1000 * L ≤ Δ
  τ_pos : 0 < τ
  tube : ∃ I : ℕ, 104 * I ≤ L ∧ 11 * L < 2 ^ I * τ

namespace Stage

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ : ℝ}

open Filter Topology

section StableNorm

-- Stable translation length at the identity.
def Norm (d : Γ → Γ → ℝ) (g : Γ) (c : ℝ) : Prop :=
  Tendsto (fun k : ℕ => d 1 (g ^ k) / k) atTop (𝓝 c)

variable (H : LHyp d 2)
include H

theorem exists_norm (g : Γ) : ∃ c, Norm d g c := by
  have h : Subadditive fun k : ℕ => d 1 (g ^ k) := fun a b => by
    have t := H.hyp.tri 1 (g ^ a) (g ^ (a + b))
    have e : d (g ^ a) (g ^ (a + b)) = d 1 (g ^ b) := by
      have := H.inv (g ^ a) 1 (g ^ b)
      rwa [mul_one, ← pow_add] at this
    linarith
  refine ⟨h.lim, h.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (H.hyp.nonneg _ _) (Nat.cast_nonneg _)

theorem Norm.nonneg {g : Γ} {c : ℝ} (h : Norm d g c) : 0 ≤ c :=
  ge_of_tendsto' h fun _ => div_nonneg (H.hyp.nonneg _ _) (Nat.cast_nonneg _)

omit H in
theorem Norm.ge {g : Γ} {c : ℝ} (h : Norm d g c)
    (hτ : ∀ (q : Γ) (m : ℕ), τ * m ≤ d q (g ^ m * q)) : τ ≤ c := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have := hτ 1 k
  rw [mul_one] at this
  rw [le_div_iff₀ (by exact_mod_cast hk)]
  exact this

theorem Norm.inv {g : Γ} {c : ℝ} (h : Norm d g c) : Norm d g⁻¹ c := by
  refine h.congr fun k => ?_
  have := H.inv (g ^ k) (g⁻¹ ^ k) 1
  rw [mul_one, inv_pow, mul_inv_cancel] at this
  rw [this, H.hyp.symm, inv_pow]

omit H in
theorem Norm.sq {g : Γ} {c : ℝ} (h : Norm d g c) : Norm d (g ^ 2) (2 * c) := by
  have h1 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h2 := (h.comp h1).const_mul 2
  refine h2.congr fun k => ?_
  simp only [Function.comp]
  rw [pow_mul]
  push_cast
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · field_simp

theorem Norm.conj {g : Γ} {c : ℝ} (h : Norm d g c) (t : Γ) : Norm d (t * g * t⁻¹) c := by
  have h0 : Tendsto (fun k : ℕ => (2 * d 1 t) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have key : ∀ k : ℕ, |d 1 ((t * g * t⁻¹) ^ k) - d 1 (g ^ k)| ≤ 2 * d 1 t := by
    intro k
    have e1 : d t (t * g ^ k) = d 1 (g ^ k) := by simpa using H.inv t 1 (g ^ k)
    have e2 : d ((t * g * t⁻¹) ^ k) (t * g ^ k) = d 1 t := by
      have := H.inv ((t * g * t⁻¹) ^ k) 1 t
      rw [mul_one, conj_pow, inv_mul_cancel_right] at this
      rw [conj_pow]
      exact this
    have t1 := H.hyp.tri 1 t ((t * g * t⁻¹) ^ k)
    have t2 := H.hyp.tri t (t * g ^ k) ((t * g * t⁻¹) ^ k)
    have t3 := H.hyp.tri t 1 ((t * g * t⁻¹) ^ k)
    have t4 := H.hyp.tri t ((t * g * t⁻¹) ^ k) (t * g ^ k)
    have e3 := H.hyp.symm t 1
    have e4 := H.hyp.symm ((t * g * t⁻¹) ^ k) (t * g ^ k)
    rw [abs_le]
    constructor <;> linarith
  have h3 : Tendsto (fun k : ℕ => d 1 ((t * g * t⁻¹) ^ k) / k - d 1 (g ^ k) / k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h0
    rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key k) (Nat.cast_nonneg _)
  have := h3.add h
  simp only [sub_add_cancel, zero_add] at this
  exact this

-- Four-point estimate for stable lengths.
theorem norm_four {g h : Γ} (hgh : Commute g h) {a b G H' : ℝ} (ha : Norm d (g * h) a)
    (hb : Norm d (g⁻¹ * h) b) (hG : Norm d g G) (hH : Norm d h H') :
    a + b ≤ max (2 * G) (2 * H') ∧ 2 * G ≤ max (a + b) (2 * H') := by
  have h0 : Tendsto (fun k : ℕ => (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have e1 : ∀ k : ℕ, d (g ^ k) (h ^ k) = d 1 ((g⁻¹ * h) ^ k) := fun k => by
    have := H.inv (g ^ k) 1 ((g⁻¹ * h) ^ k)
    rw [mul_one, hgh.inv_left.mul_pow, inv_pow, mul_inv_cancel_left] at this
    rw [hgh.inv_left.mul_pow, inv_pow]
    exact this
  have e2 : ∀ k : ℕ, d (h ^ k) ((g * h) ^ k) = d 1 (g ^ k) := fun k => by
    have := H.inv (h ^ k) 1 (g ^ k)
    rwa [mul_one, (hgh.symm.pow_pow k k).eq, ← hgh.mul_pow] at this
  have e3 : ∀ k : ℕ, d (g ^ k) ((g * h) ^ k) = d 1 (h ^ k) := fun k => by
    have := H.inv (g ^ k) 1 (h ^ k)
    rwa [mul_one, ← hgh.mul_pow] at this
  constructor
  · have h1 := ((hG.const_mul 2).max (hH.const_mul 2)).add h0
    rw [add_zero] at h1
    refine le_of_tendsto_of_tendsto (ha.add hb) h1 ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have four := H.hyp.four 1 (g ^ k) ((g * h) ^ k) (h ^ k)
    rw [e1, H.hyp.symm ((g * h) ^ k) (h ^ k), e2, e3] at four
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    rcases four with c | c
    · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hk'.le
    · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hk'.le
  · have h1 := ((ha.add hb).max (hH.const_mul 2)).add h0
    rw [add_zero] at h1
    refine le_of_tendsto_of_tendsto (hG.const_mul 2) h1 ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have four := H.hyp.four 1 (h ^ k) (g ^ k) ((g * h) ^ k)
    rw [e2, H.hyp.symm (h ^ k) (g ^ k), e1, e3] at four
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    rcases four with c | c
    · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hk'.le
    · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hk'.le

end StableNorm

section Classes

variable (hS : Stage n L Δ τ d) (hC : Const n L Δ τ)
include hS hC

omit hC in
theorem lox_of_ne {h : Γ} (hh : h ^ n ≠ 1) (q : Γ) (m : ℕ) : τ * m ≤ d q (h ^ m * q) :=
  (hS.lox h).resolve_left hh q m

-- Axis point for a power.
theorem exists_axis_pt {h p : Γ} (hh : h ^ n ≠ 1) (hp : d p (h * p) ≤ 10 * L) :
    ∃ (g p' : Γ), Commute g h ∧ (∃ i : ℕ, g = h ^ i) ∧ OnAx d 40 g p' ∧ d p p' ≤ 6 * L := by
  obtain ⟨I, hI1, hI2⟩ := hC.tube
  obtain ⟨i, p', h1, h2⟩ := exists_onAx hS.lhyp hS.geo (hS.lox_of_ne hh p) hp (I := I)
    (by linarith)
  exact ⟨_, p', (Commute.refl h).pow_left _, ⟨_, rfl⟩, h1, by linarith [hC.L_ge]⟩

omit hC in
theorem commute_of_axis {g p s t : Γ} {c : ℝ} (hp : OnAx d c g p) (hsg : Commute s g)
    (htg : Commute t g) (hs : d p (s * p) ≤ 10 * L) (ht : d p (t * p) ≤ 10 * L) :
    Commute s t := by
  obtain ⟨m, hm⟩ := exists_nat_ge Δ
  refine hS.overlap s t p (g ^ (m : ℤ) * p) hs ?_ ht ?_ ?_
  · rwa [hS.lhyp.commute_dist hsg]
  · rwa [hS.lhyp.commute_dist htg]
  · rw [zpow_natCast]
    exact hm.trans (hp.grow hS.lhyp m)

-- Excluding nontrivial `n`-torsion in a centralizer.
theorem pow_ne_one {h p s : Γ} (hh : h ^ n ≠ 1) (hp : d p (h * p) ≤ 10 * L) (hs : Commute s h)
    (hs1 : s ≠ 1) : s ^ n ≠ 1 := by
  intro hsn
  obtain ⟨g, p', -, ⟨i, rfl⟩, h1, -⟩ := hS.exists_axis_pt hC hh hp
  have hsg : Commute s (h ^ i) := hs.pow_right i
  have t1 := hS.lhyp.torsion_le hC.odd.pos hsn 1 p'
  have t2 := h1.double hS.lhyp (by norm_num) hsg
  rw [pow_one, mul_one] at t1
  have h2 : d p' (s * p') ≤ 10 * L := by linarith [hC.L_ge]
  obtain ⟨m, hm⟩ := exists_nat_ge Δ
  refine hs1 (hS.torsion s p' ((h ^ i) ^ (m : ℤ) * p') hsn h2 ?_ ?_)
  · rwa [hS.lhyp.commute_dist hsg]
  · rw [zpow_natCast]
    exact hm.trans (h1.grow hS.lhyp m)

-- Reduction of a commuting element by a power.
theorem exists_short {h p s : Γ} (hh : h ^ n ≠ 1) (hp : d p (h * p) ≤ L) (hs : Commute s h) :
    ∃ (g p' : Γ) (i : ℤ), (∃ j : ℕ, g = h ^ j) ∧ OnAx d 40 g p' ∧
      d p' ((h ^ i * s) * p') ≤ L := by
  have hL := hC.L_ge
  obtain ⟨g, p', -, ⟨i, rfl⟩, h1, -⟩ := hS.exists_axis_pt hC hh (by linarith)
  have hsg : Commute s (h ^ i) := hs.pow_right i
  have hhg : Commute h (h ^ i) := (Commute.refl h).pow_right i
  have h2 := h1.disp_le hS.lhyp (by norm_num) hhg p
  obtain ⟨j, hj⟩ := h1.euclid hS.lhyp (by norm_num) (h1.commute hS.lhyp hsg) hhg hC.τ_pos
    (hS.lox_of_ne hh p')
  refine ⟨_, p', -j, ⟨i, rfl⟩, h1, ?_⟩
  have e := hS.lhyp.dist_zpow h (-j) (h ^ j * p') (s * p')
  rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← mul_assoc] at e
  linarith

-- Commutativity of the centralizer.
theorem commute_of_commute {h p s t : Γ} (hh : h ^ n ≠ 1) (hp : d p (h * p) ≤ L)
    (hs : Commute s h) (ht : Commute t h) : Commute s t := by
  have hL := hC.L_ge
  obtain ⟨g, p', i, ⟨j, rfl⟩, h1, h2⟩ := hS.exists_short hC hh hp hs
  have hhg : Commute h (h ^ j) := (Commute.refl h).pow_right j
  have h3 := h1.disp_le hS.lhyp (by norm_num) hhg p
  obtain ⟨k, hk⟩ := h1.euclid hS.lhyp (by norm_num) (h1.commute hS.lhyp (ht.pow_right j)) hhg
    hC.τ_pos (hS.lox_of_ne hh p')
  have e := hS.lhyp.dist_zpow h (-k) (h ^ k * p') (t * p')
  rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← mul_assoc] at e
  have c := hS.commute_of_axis h1 ((hhg.zpow_left i).mul_left (hs.pow_right j))
    ((hhg.zpow_left (-k)).mul_left (ht.pow_right j)) (by linarith) (by linarith)
  -- cancel the powers of `h`
  have c1 : Commute s (h ^ (-k) * t) := by
    have h5 : Commute (h ^ (-i)) (h ^ (-k) * t) :=
      (((Commute.refl h).zpow_left (-i)).zpow_right (-k)).mul_right (ht.symm.zpow_left (-i))
    have := h5.mul_left c
    rwa [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at this
  have c2 : Commute s (h ^ k) := hs.zpow_right k
  have := c2.mul_right c1
  rwa [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at this

omit hC in
theorem eq_one_of_sq (hC : Const n L Δ τ) {t : Γ} (ht : t ^ 2 = 1) : t = 1 := by
  rcases hS.lox t with h | h
  · obtain ⟨k, hk⟩ := hC.odd
    rw [hk, pow_succ, pow_mul, ht, one_pow, one_mul] at h
    exact h
  · have := h 1 2
    rw [ht, one_mul, hS.lhyp.hyp.self] at this
    push_cast at this
    linarith [hC.τ_pos]

-- Conjugates in the centralizer.
theorem commute_of_conj {h p t : Γ} (hh : h ^ n ≠ 1) (hp : d p (h * p) ≤ L)
    (ht : Commute (t * h * t⁻¹) h) : Commute t h := by
  have hL := hC.L_ge
  have hτ := hC.τ_pos
  have H := hS.lhyp
  have triv : ∀ {s : Γ} {c : ℝ}, Commute s h → Norm d s c → s ≠ 1 → τ ≤ c := fun hs hc hs1 =>
    hc.ge (hS.lox_of_ne (hS.pow_ne_one hC hh (by linarith) hs hs1))
  have hh1 : h ≠ 1 := by rintro rfl; exact hh (one_pow n)
  obtain ⟨c, hc⟩ := exists_norm H h
  have hcτ := triv (Commute.refl h) hc hh1
  set h' := t * h * t⁻¹ with hh'
  have hc' : Norm d h' c := hc.conj H t
  obtain ⟨a, ha⟩ := exists_norm H (h' * h)
  obtain ⟨b, hb⟩ := exists_norm H (h'⁻¹ * h)
  have ha0 := ha.nonneg H
  have hb0 := hb.nonneg H
  obtain ⟨f1, -⟩ := norm_four H ht ha hb hc' hc
  have k1 : Commute (h' * h) (h'⁻¹ * h) :=
    ((Commute.refl h').inv_right.mul_right ht).mul_left
      ((ht.symm.inv_right).mul_right (Commute.refl h))
  have e1 : h' * h * (h'⁻¹ * h) = h ^ 2 := by
    rw [mul_assoc, ← mul_assoc h, ht.symm.inv_right.eq, pow_two]
    group
  have e2 : (h' * h)⁻¹ * (h'⁻¹ * h) = h'⁻¹ ^ 2 := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc h'⁻¹ h'⁻¹ h, ← pow_two,
      ((ht.inv_left).pow_left 2).eq, inv_mul_cancel_left]
  obtain ⟨f2, -⟩ := norm_four H k1 (by rw [e1]; exact hc.sq) (by rw [e2]; exact (hc'.inv H).sq)
    ha hb
  rw [max_self] at f1
  have hcase : a = 0 ∨ b = 0 := by
    rcases le_total (2 * a) (2 * b) with h3 | h3
    · rw [max_eq_right h3] at f2
      left; linarith
    · rw [max_eq_left h3] at f2
      right; linarith
  rcases hcase with h0 | h0
  · -- `t` inverts `h`
    exfalso
    have h1 : h' * h = 1 := by
      by_contra hne
      linarith [triv (ht.mul_left (Commute.refl h)) ha hne]
    have h2 : t * h * t⁻¹ = h⁻¹ := eq_inv_of_mul_eq_one_left h1
    have h3 : t * h⁻¹ * t⁻¹ = h := by
      have := congrArg (·⁻¹) h2
      simpa [mul_assoc] using this
    have h4 : Commute (t ^ 2) h := by
      have : t ^ 2 * h * (t ^ 2)⁻¹ = h := by
        calc t ^ 2 * h * (t ^ 2)⁻¹ = t * (t * h * t⁻¹) * t⁻¹ := by rw [pow_two]; group
          _ = h := by rw [h2, h3]
      exact mul_inv_eq_iff_eq_mul.1 this
    have h5 : t ^ 2 ≠ 1 := by
      intro h5
      have h6 := hS.eq_one_of_sq hC h5
      rw [h6, one_mul, inv_one, mul_one] at h2
      apply hh1
      refine hS.eq_one_of_sq hC ?_
      rw [pow_two]
      nth_rw 1 [h2]
      exact inv_mul_cancel h
    obtain ⟨x, hx⟩ := exists_norm H (t ^ 2)
    obtain ⟨y, hy⟩ := exists_norm H (t ^ 2 * h)
    have hxτ := triv h4 hx h5
    have hy' : Norm d ((t ^ 2)⁻¹ * h) y := by
      have := (hy.conj H t).inv H
      convert this using 1
      calc (t ^ 2)⁻¹ * h = h * (t ^ 2)⁻¹ := h4.inv_left.eq
        _ = (t * h * t⁻¹)⁻¹ * (t ^ 2)⁻¹ := by rw [h2, inv_inv]
        _ = _ := by group
    obtain ⟨g1, -⟩ := norm_four H h4 hy hy' hx hc
    have k2 : Commute (t ^ 2 * h) ((t ^ 2)⁻¹ * h) :=
      ((Commute.refl (t ^ 2)).inv_right.mul_right h4).mul_left
        ((h4.symm.inv_right).mul_right (Commute.refl h))
    have e3 : t ^ 2 * h * ((t ^ 2)⁻¹ * h) = h ^ 2 := by
      rw [mul_assoc, ← mul_assoc h, h4.symm.inv_right.eq, pow_two h]
      group
    have e4 : (t ^ 2 * h)⁻¹ * ((t ^ 2)⁻¹ * h) = (t ^ 2)⁻¹ ^ 2 := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc (t ^ 2)⁻¹ (t ^ 2)⁻¹ h, ← pow_two,
        ((h4.inv_left).pow_left 2).eq, inv_mul_cancel_left]
    obtain ⟨g2, -⟩ := norm_four H k2 (by rw [e3]; exact hc.sq) (by rw [e4]; exact (hx.inv H).sq)
      hy hy'
    rw [max_self] at g2
    rcases le_total (2 * x) (2 * c) with h7 | h7
    · rw [max_eq_right h7] at g1; linarith
    · rw [max_eq_left h7] at g1; linarith
  · have h1 : h'⁻¹ * h = 1 := by
      by_contra hne
      linarith [triv (ht.inv_left.mul_left (Commute.refl h)) hb hne]
    have h2 : t * h * t⁻¹ = h := (inv_mul_eq_one.1 h1)
    exact mul_inv_eq_iff_eq_mul.1 h2

-- Centralizer of a nontrivial element in the class.
theorem commute_of_commute_ne {h p s t : Γ} (hh : h ^ n ≠ 1) (hp : d p (h * p) ≤ L)
    (hs : Commute s h) (hs1 : s ≠ 1) (hts : Commute t s) : Commute t h := by
  have hL := hC.L_ge
  have H := hS.lhyp
  obtain ⟨g, p', -, ⟨i, rfl⟩, h1, -⟩ := hS.exists_axis_pt hC hh (by linarith)
  have hhg : Commute h (h ^ i) := (Commute.refl h).pow_right i
  have h2 := h1.disp_le H (by norm_num) hhg p
  obtain ⟨j, hj⟩ := h1.pow_onAx H (hs.pow_right i) hC.τ_pos
    (hS.lox_of_ne (hS.pow_ne_one hC hh (by linarith) hs hs1) p') 0
  obtain ⟨h3, -⟩ := hj j le_rfl
  have c1 : Commute h (s ^ j) := hs.symm.pow_right j
  have c2 : Commute (t * h * t⁻¹) (s ^ j) := by
    have hts' : Commute t (s ^ j) := hts.pow_right j
    exact (hts'.mul_left c1).mul_left hts'.inv_left
  have h4 := h3.disp_le H (by norm_num) c2 (t * p')
  have e : t * h * t⁻¹ * (t * p') = t * (h * p') := by group
  rw [e, H.inv] at h4
  exact hS.commute_of_conj hC hh hp
    (hS.commute_of_axis h3 c2 c1 (by linarith) (by linarith))

end Classes

end Stage

end MathlibExt.GroupTheory.BoundedBurnside
