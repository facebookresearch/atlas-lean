/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Line
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Filling
import Mathlib.Tactic.Linarith

/-! # Power relations on the primitive lines -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric Subgroup

variable {G : Type} {X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {k m : ℕ} [NeZero k] {δ : ℝ} {g t : G}

private theorem zpow_lower (v : VertexMetric X) (h : IsDeltaHyperbolic X 4)
    (ht : 100 < shift X t) {i : ℤ} (hi : i ≠ 0) (x : X) :
    70 * (i.natAbs : ℝ) ≤ mv (t ^ i) x := by
  have H (n : ℕ) (hn : n ≠ 0) : 70 * (n : ℝ) ≤ mv (t ^ n) x := by
    have hp : (n : ℝ) * 100 ≤ n * shift X t :=
      mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _)
    have h₁ := lower_power v h (by norm_num) (Nat.pos_of_ne_zero hn) t (by linarith) x
    linarith [shift_le t x, Nat.cast_nonneg (α := ℝ) n]
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    exact H n (fun he => hi (by rw [he]; rfl))
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, mv_inv, Int.natAbs_neg, ← Nat.cast_succ, zpow_natCast,
      Int.natAbs_natCast]
    exact H (n+1) (by omega)

omit [IsIsometricSMul G X] in
private theorem root_choice (ct : CentralLines G) (hg : ¬ IsOfFinOrder g) :
    ∃ t : G, ¬ IsOfFinOrder t ∧ (∀ a, Commute a t ↔ a ∈ zpowers t) ∧
      ∃ i : ℤ, i ≠ 0 ∧ t ^ i = g := by
  have hne : g ≠ 1 := fun he => hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by rwa [pow_one]⟩)
  obtain ⟨t, ht⟩ := ct g hne
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp ((ht g).mp (Commute.refl g))
  have hn : i ≠ 0 := by intro e; rw [e, zpow_zero] at hi; exact hne hi.symm
  refine ⟨t, fun hf => hg (hi ▸ hf.zpow), fun a => ?_, i, hn, hi⟩
  constructor
  · intro ha
    exact (ht a).mp (by rw [← hi]; exact ha.zpow_right i)
  · intro ha
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp ha
    exact (Commute.refl _).zpow_left j

private theorem exists_axis (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (dr : Drift G X δ m) (hk : δ ≤ k) (x : Wide X k)
    (ht : ¬ IsOfFinOrder t) (hc : ∀ a, Commute a t ↔ a ∈ zpowers t)
    (hs : shift (Wide X k) t ≤ 100) : ∃ a : Axis G (Wide X k), a.root = t := by
  have : Nonempty (Wide X k) := ⟨x⟩
  have he : ∃ n : ℕ, 10000 ≤ shift (Wide X k) (t ^ n) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (10000 * (k : ℝ) * m)
    have hp : 1 ≤ n := by
      by_contra! h₀
      rw [show n = 0 by omega, Nat.cast_zero] at hn
      exact not_lt.mpr (by positivity) hn
    obtain ⟨z, hz⟩ := min_vertex (Wide.vertex (k := k) v) (t ^ n)
    refine ⟨n, ?_⟩
    by_contra! hu
    have hh := power_far v h hd dr ht hp z
    rw [hz] at hh
    exact not_le.mpr hn (hh.trans (by gcongr))
  obtain ⟨j, hj, hj', hl⟩ := Axis.choose_jump (Wide.vertex v) (Wide.hyp h hk) hs he
  exact ⟨⟨t, ht, hc, hs, j, hj, hj', hl⟩, rfl⟩

/-- An infinite-order element lies on a marked line if a positive power moves by at most its
exponent in the coarsened metric, under the stated hyperbolicity, drift, centraliser and scale
bounds. -/
public theorem mem_line (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (dr : Drift G X δ m) (ct : CentralLines G) (hk : δ ≤ k) (x : Wide X k)
    (hg : ¬ IsOfFinOrder g) {n : ℕ} (hn : 0 < n) (hs : mv (g ^ n) x ≤ n) :
    ∃ l : Line G (Wide X k), g ∈ l.carrier := by
  obtain ⟨t, ht, hc, i, hi, rfl⟩ := root_choice ct hg
  have hp : shift (Wide X k) t ≤ 100 := by
    by_contra! H
    rw [← zpow_natCast, ← zpow_mul] at hs
    have hn' : (n : ℤ) ≠ 0 := by omega
    have hm := zpow_lower (Wide.vertex v) (Wide.hyp h hk) H (mul_ne_zero hi hn') x
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hm
    have h₀ : (1 : ℝ) ≤ i.natAbs := by exact_mod_cast (show 1 ≤ i.natAbs by omega)
    have h₁ := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [show (0 : ℝ) < n by exact_mod_cast hn]
  obtain ⟨a, ha⟩ := exists_axis v h hd dr hk x ht hc hp
  exact ⟨⟨zpowers t, a, by rw [ha]⟩, mem_zpowers_iff.mpr ⟨i, rfl⟩⟩

namespace Line

variable {ν : G → ℕ} {N : ℕ}

/-- The rotation subgroup on a primitive line. -/
@[expose] public noncomputable def rotations (ν : G → ℕ) (l : Line G X) : Subgroup G :=
  zpowers (l.axis.root ^ ν l.axis.root)

omit [IsIsometricSMul G X] in
/-- A rotation belongs to the underlying cyclic group. -/
public theorem rotations_le (ν : G → ℕ) (l : Line G X) : rotations ν l ≤ l.carrier := by
  rw [rotations, ← l.axis_eq]
  exact zpowers_le.mpr (Subgroup.pow_mem _ (mem_zpowers _) _)

omit [IsIsometricSMul G X] in
/-- A rotation is precisely a power of a line element with exponent given by the chosen root’s
label. -/
public theorem rotate_iff (l : Line G X) (ν : G → ℕ) {u : G} :
    u ∈ rotations ν l ↔ ∃ a ∈ l.carrier, a ^ ν l.axis.root = u := by
  rw [rotations, ← l.axis_eq, mem_zpowers_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, mem_zpowers_iff.mpr ⟨i, rfl⟩, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    refine ⟨i, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

omit [IsIsometricSMul G X] in
/-- A nonidentity element of a line has infinite order. -/
public theorem long_mem (l : Line G X) {a : G} (ha : a ∈ l.carrier) (hn : a ≠ 1) :
    ¬ IsOfFinOrder a := by
  rw [← l.axis_eq] at ha
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
  intro hf
  obtain ⟨n, h₁, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  rw [← zpow_natCast, ← zpow_mul] at he
  have hh := (injective_zpow_iff_not_isOfFinOrder.mpr l.axis.long) (he.trans (zpow_zero _).symm)
  have hi : i ≠ 0 := fun e => hn (by rw [e, zpow_zero])
  exact (mul_ne_zero hi (show (n : ℤ) ≠ 0 by omega)) hh

omit [IsIsometricSMul G X] in
/-- Under `Labelling`, all nonidentity elements of a line have the label of its chosen root. -/
public theorem label (l : Line G X) (hν : Labelling ν N) {a : G}
    (ha : a ∈ l.carrier) (hn : a ≠ 1) : ν a = ν l.axis.root := by
  apply hν.commute _ _ (l.long_mem ha hn) l.axis.long
  rwa [l.axis.primitive, l.axis_eq]

/-- For a labelling invariant under conjugation and constant on commuting infinite-order
pairs, conjugation transports rotations to rotations. -/
public theorem conjugate_rotation (l : Line G X) (hν : Labelling ν N) (g : G)
    {a : G} (ha : a ∈ rotations ν l) : g * a * g⁻¹ ∈ rotations ν (g • l) := by
  obtain ⟨u, hu, rfl⟩ := (l.rotate_iff ν).mp ha
  have he : g * l.axis.root * g⁻¹ ∈ (g • l).carrier := by
    rw [carrier_smul]
    exact ⟨_, l.axis_eq ▸ mem_zpowers _, rfl⟩
  have hn : g * l.axis.root * g⁻¹ ≠ 1 := by
    intro e
    have H : l.axis.root = 1 := by simpa [mul_assoc] using congrArg (fun z => g⁻¹ * (z * g)) e
    exact l.axis.long (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by rwa [pow_one]⟩)
  have hlabel := (g • l).label hν he hn
  rw [hν.conj] at hlabel
  apply ((g • l).rotate_iff ν).mpr
  exact ⟨g * u * g⁻¹, by rw [carrier_smul]; exact ⟨u, hu, rfl⟩, by rw [← hlabel, conj_pow]⟩

/-- Displacement greater than `T` for nonidentity labelled rotations in the coarsened space
under the stated vertex, hyperbolicity, drift and label-size bounds. -/
public theorem far (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (dr : Drift G X δ m) (l : Line G (Wide X k)) (hν : Labelling ν N) {T : ℝ}
    (hT : T * k * m ≤ N) {a : G} (ha : a ∈ rotations ν l) (hn : a ≠ 1) (x : Wide X k) :
    T < mv a x := by
  obtain ⟨u, hu, rfl⟩ := (l.rotate_iff ν).mp ha
  have ht := l.long_mem hu (fun e => hn (by rw [e, one_pow]))
  have hp := (hν.size l.axis.root).2
  have H := power_far v h hd dr ht (Nat.pos_of_ne_zero (by omega : ν l.axis.root ≠ 0)) x
  have hp' : (N : ℝ) < ν l.axis.root := by exact_mod_cast hp
  by_contra! hf
  exact not_lt.mpr (H.trans (le_trans (by gcongr) hT)) hp'

end Line

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
