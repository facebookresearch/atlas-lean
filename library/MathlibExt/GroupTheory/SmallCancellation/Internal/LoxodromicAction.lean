/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import MathlibExt.GroupTheory.SmallCancellation.Internal.Orbits

import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.SmallCancellation.Internal.Displacement

/-!
# Actions with linear growth modulo a normal subgroup

This file studies an action on a hyperbolic space for which a subgroup `M` acts trivially, every
element `g` has `gⁿ ∈ M` or satisfies `k ≤ ρ d(y₀, gᵏ y₀)` for every `k`, and, for some constants
`A` and `B`, `d(x, y) ≤ B + A (d(x, g x) + d(y, g y))` for all points `x`, `y` and every `g ∉ M`
with `gⁿ ∈ M`, where `n > 0` and `ρ ≥ 1` (`LoxAct`). For `M` normal and `gⁿ ∉ M` it proves, in
`Γ ⧸ M`, that some positive power of every `h` that commutes with `g` is an integer power of `g`,
possibly the trivial one (`LoxAct.commens`), and that `k ≤ ρ d(y₀, g y₀)` if `g` is a `k`-th power
(`LoxAct.root_bound`).

For `M = N' ⊔ ⟨z⟩`, with `N'` normal and `z` central, of infinite order modulo `N'`, it proves
`LoxAct.gen_comm`. Let `δ ≥ 1`, let `d(x, y) ≤ Br + d(x, g x) + d(y, g y)` for all points `x`, `y`
and every `g ∉ M` with `gⁿ ∈ M`, and suppose that any two elements that move two points at distance
at least `Ds` by at most `200 δ` commute in `Γ ⧸ N'`. Then `g` and `h` commute in `Γ ⧸ N'` if
`d(x, y) ≥ Ds + Br + 500 δ + 10 + 20 s` for some points `x`, `y`, where `s` is the sum of the
displacements of `x` and `y` under `g` and `h`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

/-- An action for which `M` acts trivially, every element `g` has `gⁿ ∈ M` or satisfies
`k ≤ ρ d(y₀, gᵏ y₀)` for every `k`, and, for some constants `A` and `B`,
`d(x, y) ≤ B + A (d(x, g x) + d(y, g y))` for all points `x`, `y` and every `g ∉ M` with `gⁿ ∈ M`.
The numbers `n` and `ρ` are positive. -/
structure LoxAct {δ : ℕ} (X : GSpace Γ δ) (M : Subgroup Γ) (n ρ : ℕ) (y₀ : X.V) : Prop where
  pos : 0 < n
  one : 1 ≤ ρ
  triv : ∀ g ∈ M, ∀ x, X.act g x = x
  gap : ∀ g, g ^ n ∈ M ∨ ∀ k : ℕ, k ≤ ρ * X.d y₀ (X.act (g ^ k) y₀)
  rot : ∃ B A, ∀ (x y : X.V) (g : Γ), g ^ n ∈ M → g ∉ M →
    X.d x y ≤ B + A * (X.d x (X.act g x) + X.d y (X.act g y))

/-- For `N` normal and `z` central, elements that are congruent modulo `N ⊔ ⟨z⟩` to two commuting
elements commute modulo `N`. -/
theorem comm_of_cosets {z : Γ} {N : Subgroup Γ} (hN : N.Normal) (hz : ∀ g, z * g = g * z)
    {g h a b : Γ} (hab : a * b = b * a)
    (hg : a⁻¹ * g ∈ N ⊔ zpowers z) (hh : b⁻¹ * h ∈ N ⊔ zpowers z) : g * h * g⁻¹ * h⁻¹ ∈ N := by
  have dec : ∀ u w : Γ, u⁻¹ * w ∈ N ⊔ zpowers z →
      ∃ i : ℤ, (w : Γ ⧸ N) = (u : Γ ⧸ N) * (z : Γ ⧸ N) ^ i := by
    intro u w hw
    obtain ⟨m, hm, s, hs, hms⟩ := mem_sup_of_normal_left.1 hw
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hs
    refine ⟨i, ?_⟩
    have : w = u * (m * z ^ i) := by rw [hms]; group
    rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff m).2 hm,
      one_mul, QuotientGroup.mk_zpow]
  obtain ⟨i, hi⟩ := dec a g hg
  obtain ⟨j, hj⟩ := dec b h hh
  have hzc : ∀ q : Γ ⧸ N, Commute (z : Γ ⧸ N) q := by
    intro q
    induction q using QuotientGroup.induction_on with | H q =>
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hz]
  have hab' : Commute (a : Γ ⧸ N) (b : Γ ⧸ N) := by
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hab]
  have hc : Commute (g : Γ ⧸ N) (h : Γ ⧸ N) := by
    rw [hi, hj]
    exact ((hab'.mul_right ((hzc _).symm.zpow_right j)).mul_left
      (((hzc _).zpow_left i).mul_right (((Commute.refl _).zpow_left i).zpow_right j)))
  rw [← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hc.eq]; group

namespace LoxAct
variable {δ : ℕ} {X : GSpace Γ δ} {M : Subgroup Γ} {n ρ : ℕ} {y₀ : X.V}

/-- Elements of the same class modulo `M` act in the same way. -/
private theorem act_eq (H : LoxAct X M n ρ y₀) {g h : Γ} (hgh : (g : Γ ⧸ M) = h) (v : X.V) :
    X.act g v = X.act h v := by
  have := QuotientGroup.eq.1 hgh
  rw [show h = g * (g⁻¹ * h) by group, X.act_mul, H.triv _ this]

/-- An element `g` with `gⁿ ∉ M` satisfies `k ≤ ρ d(y₀, gᵏ y₀)` for every `k`. -/
theorem lin (H : LoxAct X M n ρ y₀) {g : Γ} (hg : g ^ n ∉ M) (k : ℕ) :
    k ≤ ρ * X.d y₀ (X.act (g ^ k) y₀) := (H.gap g).resolve_left hg k

/-- An element whose `n`-th power is not in `M` has infinite order modulo `M`. -/
theorem zpow_mem (H : LoxAct X M n ρ y₀) {g : Γ} (hg : g ^ n ∉ M) {m : ℤ} (hm : g ^ m ∈ M) :
    m = 0 := by
  by_contra hne
  have hk := H.lin hg m.natAbs
  have hmem : g ^ m.natAbs ∈ M := by
    rcases Int.natAbs_eq m with e | e
    · rw [e, zpow_natCast] at hm; exact hm
    · rw [e, zpow_neg, zpow_natCast] at hm; exact (inv_mem_iff).1 hm
  rw [H.triv _ hmem, X.d_self] at hk
  have : 0 < m.natAbs := Int.natAbs_pos.2 hne
  omega

/-- An element with `n`-th power in `M` that commutes, as an isometry, with an element whose `n`-th
power is not in `M` lies in `M`. -/
private theorem per_trivial (H : LoxAct X M n ρ y₀) {g w : Γ} (hg : g ^ n ∉ M) (hc : X.CommG g w)
    (hw : w ^ n ∈ M) : w ∈ M := by
  by_contra hne
  obtain ⟨B, A, hB⟩ := H.rot
  obtain ⟨E, hE⟩ : ∃ E, E = B + A * (X.d y₀ (X.act w y₀) + X.d y₀ (X.act w y₀)) := ⟨_, rfl⟩
  have h1 := hB y₀ (X.act (g ^ (ρ * (E + 1))) y₀) w hw hne
  rw [X.commG_pow hc, X.act_iso, ← hE] at h1
  have h2 := Nat.le_of_mul_le_mul_left (H.lin hg (ρ * (E + 1))) H.one
  omega

/-- An element with a positive power in `M` that commutes, as an isometry, with an element whose
`n`-th power is not in `M` lies in `M`. -/
theorem tors_trivial (H : LoxAct X M n ρ y₀) {g w : Γ} (hg : g ^ n ∉ M) (hc : X.CommG g w) {k : ℕ}
    (hk : 0 < k) (hw : w ^ k ∈ M) : w ∈ M := by
  rcases H.gap w with h | h
  · exact H.per_trivial hg hc h
  · have := h k
    rw [H.triv _ hw, X.d_self] at this
    omega

/-- For `M` normal, elements that commute modulo `M` commute as isometries. -/
theorem commG_of (H : LoxAct X M n ρ y₀) [M.Normal] {g h : Γ}
    (hc : Commute (g : Γ ⧸ M) (h : Γ ⧸ M)) : X.CommG g h := by
  intro x
  rw [← X.act_mul, ← X.act_mul]
  exact H.act_eq (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact hc.eq.symm) x

/-- For `M` normal, if `gⁿ ∉ M` and `h` commutes with `g` modulo `M`, then some positive power of
`h` is an integer power of `g` modulo `M`. The exponent of `g` may be `0`. -/
theorem commens (H : LoxAct X M n ρ y₀) [M.Normal] {g h : Γ} (hg : g ^ n ∉ M)
    (hc : Commute (g : Γ ⧸ M) (h : Γ ⧸ M)) :
    ∃ p : ℕ, 0 < p ∧ ∃ q : ℤ, (h : Γ ⧸ M) ^ p = (g : Γ ⧸ M) ^ q := by
  obtain ⟨K, hK, h3⟩ := X.good_power g y₀ ρ (H.lin hg)
  have hGlox : (g ^ K) ^ n ∉ M := by
    intro hmem
    rw [← pow_mul, ← zpow_natCast] at hmem
    have := H.zpow_mem hg hmem
    have : 0 < K * n := Nat.mul_pos hK H.pos
    omega
  have hhG : X.CommG (g ^ K) h := by
    apply H.commG_of
    rw [QuotientGroup.mk_pow]; exact hc.pow_left K
  obtain ⟨q, hq, j, hj⟩ := X.commens_core h3 hhG ρ H.one (fun w => w ∈ M)
    (fun w hw => by
      rcases H.gap w with h' | h'
      · exact Or.inl (H.per_trivial hGlox hw h')
      · exact Or.inr h')
  refine ⟨q, hq, K * j, ?_⟩
  have := (QuotientGroup.eq_one_iff _).2 hj
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_zpow, QuotientGroup.mk_pow,
    zpow_neg] at this
  rw [zpow_mul, zpow_natCast]
  exact mul_inv_eq_one.1 this

/-- For `M` normal, if `gⁿ ∉ M` and `g` is a `k`-th power modulo `M`, then `k ≤ ρ d(y₀, g y₀)`. -/
theorem root_bound (H : LoxAct X M n ρ y₀) [M.Normal] {g B : Γ} {k : ℕ} (hg : g ^ n ∉ M)
    (h : (g : Γ ⧸ M) = (B : Γ ⧸ M) ^ k) : k ≤ ρ * X.d y₀ (X.act g y₀) := by
  rcases H.gap B with hB | hB
  · exfalso; apply hg
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, h, ← pow_mul, mul_comm, pow_mul,
      ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 hB, one_pow]
  · rw [H.act_eq (h.trans (QuotientGroup.mk_pow _ _ _).symm)]
    exact hB k

/-- **Powers of conjugates**: for `M` normal, `uⁿ ∉ M`, `a : ℕ` and `b : ℤ`, if the `a`-th power of
a conjugate of `u` is the `b`-th power of `u` modulo `M`, then `b = a` or `b = -a`. -/
private theorem conj_pow (H : LoxAct X M n ρ y₀) [M.Normal] {u c : Γ} (hu : u ^ n ∉ M) {a : ℕ}
    {b : ℤ} (h : ((c * u * c⁻¹ : Γ) : Γ ⧸ M) ^ a = (u : Γ ⧸ M) ^ b) : (b = a ∨ b = -a) := by
  have hsub : ∀ i j, X.d y₀ (X.act (u ^ (i + j)) y₀) ≤
      X.d y₀ (X.act (u ^ i) y₀) + X.d y₀ (X.act (u ^ j) y₀) := by
    intro i j
    have t := X.d_tri y₀ (X.act (u ^ i) y₀) (X.act (u ^ (i + j)) y₀)
    rw [X.orbit_dist] at t
    exact t
  -- comparison of the two orbits
  have cmp : ∀ k : ℕ, X.d y₀ (X.act (u ^ (b.natAbs * k)) y₀) =
      X.d (X.act c⁻¹ y₀) (X.act (u ^ (a * k)) (X.act c⁻¹ y₀)) := by
    intro k
    have e1 : X.act (u ^ (b * k)) y₀ = X.act (c * u ^ (a * k) * c⁻¹) y₀ := by
      apply H.act_eq
      rw [QuotientGroup.mk_zpow, zpow_mul, ← h, zpow_natCast, ← pow_mul, ← QuotientGroup.mk_pow,
        _root_.conj_pow]
    have e2 : X.d y₀ (X.act (c * u ^ (a * k) * c⁻¹) y₀) =
        X.d (X.act c⁻¹ y₀) (X.act (u ^ (a * k)) (X.act c⁻¹ y₀)) := by
      have := X.act_iso c (X.act c⁻¹ y₀) (X.act (u ^ (a * k)) (X.act c⁻¹ y₀))
      rw [X.act_cancel_inv, ← X.act_mul, ← X.act_mul] at this
      exact this
    have e3 : X.d y₀ (X.act (u ^ (b * k)) y₀) = X.d y₀ (X.act (u ^ (b.natAbs * k)) y₀) := by
      rcases Int.natAbs_eq b with e | e
      · have : b * (k : ℤ) = ((b.natAbs * k : ℕ) : ℤ) := by rw [Nat.cast_mul, ← e]
        rw [this, zpow_natCast]
      · have : b * (k : ℤ) = -((b.natAbs * k : ℕ) : ℤ) := by
          rw [Nat.cast_mul, ← neg_mul, ← e]
        rw [this, X.orbit_symm]
    rw [← e2, ← e1, e3]
  have hG : ∀ m : ℕ, X.d (X.act c⁻¹ y₀) (X.act (u ^ m) (X.act c⁻¹ y₀)) ≤
      X.d y₀ (X.act (u ^ m) y₀) + 2 * X.d y₀ (X.act c⁻¹ y₀) ∧ X.d y₀ (X.act (u ^ m) y₀) ≤
      X.d (X.act c⁻¹ y₀) (X.act (u ^ m) (X.act c⁻¹ y₀)) + 2 * X.d y₀ (X.act c⁻¹ y₀) := by
    intro m
    have t1 := X.d_tri (X.act c⁻¹ y₀) y₀ (X.act (u ^ m) (X.act c⁻¹ y₀))
    have t2 := X.d_tri y₀ (X.act (u ^ m) y₀) (X.act (u ^ m) (X.act c⁻¹ y₀))
    have t3 := X.d_tri y₀ (X.act c⁻¹ y₀) (X.act (u ^ m) y₀)
    have t4 := X.d_tri (X.act c⁻¹ y₀) (X.act (u ^ m) (X.act c⁻¹ y₀)) (X.act (u ^ m) y₀)
    have i1 := X.act_iso (u ^ m) y₀ (X.act c⁻¹ y₀)
    have i2 := X.act_iso (u ^ m) (X.act c⁻¹ y₀) y₀
    have c1 := X.d_comm (X.act c⁻¹ y₀) y₀
    omega
  have := trans_eq (fun k => X.d y₀ (X.act (u ^ k) y₀)) hsub ρ (H.lin hu) a b.natAbs
    (2 * X.d y₀ (X.act c⁻¹ y₀)) (fun k => by rw [cmp]; exact (hG _).1)
    (fun k => by rw [cmp]; exact (hG _).2)
  rcases Int.natAbs_eq b with e | e
  · left; rw [e, ← this]
  · right; rw [e, ← this]

/-- For `M` normal, if none of `g`, `h` and their commutator `u` has its `n`-th power in `M`, then
`u` does not commute, modulo `M`, with both of its conjugates by `g` and by `h`. -/
private theorem commutator_absurd (H : LoxAct X M n ρ y₀) [M.Normal] {g h : Γ} (hg : g ^ n ∉ M)
    (hh : h ^ n ∉ M) (hu : (g * h * g⁻¹ * h⁻¹) ^ n ∉ M)
    (h1 : Commute ((g * h * g⁻¹ * h⁻¹ : Γ) : Γ ⧸ M)
      ((g * (g * h * g⁻¹ * h⁻¹) * g⁻¹ : Γ) : Γ ⧸ M))
    (h2 : Commute ((g * h * g⁻¹ * h⁻¹ : Γ) : Γ ⧸ M)
      ((h * (g * h * g⁻¹ * h⁻¹) * h⁻¹ : Γ) : Γ ⧸ M)) : False := by
  obtain ⟨u, hud⟩ : ∃ u, u = g * h * g⁻¹ * h⁻¹ := ⟨_, rfl⟩
  rw [← hud] at hu h1 h2
  -- torsion elements commuting with `u` are trivial, in the quotient
  have tors : ∀ (x : Γ ⧸ M) (k : ℕ), Commute (u : Γ ⧸ M) x → 0 < k → x ^ k = 1 → x = 1 := by
    intro x k hx hk hxk
    induction x using QuotientGroup.induction_on with | H x =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hxk
    exact (QuotientGroup.eq_one_iff x).2 (H.tors_trivial hu (H.commG_of hx) hk hxk)
  have inf : ∀ (c : Γ), c ^ n ∉ M → ∀ m : ℤ, (c : Γ ⧸ M) ^ m = 1 → m = 0 := by
    intro c hc m hm
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff] at hm
    exact H.zpow_mem hc hm
  -- an element of linear growth whose conjugate of `u` commutes with `u` commutes with `u`
  have comm : ∀ c : Γ, c ^ n ∉ M → Commute (u : Γ ⧸ M) ((c * u * c⁻¹ : Γ) : Γ ⧸ M) →
      Commute (c : Γ ⧸ M) (u : Γ ⧸ M) := by
    intro c hc hcu
    obtain ⟨p, hp, q, hpq⟩ := H.commens hu hcu
    have ev : ((c * u * c⁻¹ : Γ) : Γ ⧸ M) = (c : Γ ⧸ M) * u * (c : Γ ⧸ M)⁻¹ := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rcases H.conj_pow hu hpq with hq | hq
    · -- `c u c⁻¹ = u`
      have h3 : ((c * u * c⁻¹ : Γ) : Γ ⧸ M) * (u : Γ ⧸ M)⁻¹ = 1 := by
        apply tors _ p (hcu.mul_right (Commute.refl _).inv_right) hp
        rw [(hcu.symm.inv_right).mul_pow, hpq, hq, zpow_natCast, inv_pow, mul_inv_cancel]
      have h4 := mul_inv_eq_one.1 h3
      rw [ev] at h4
      rw [Commute, SemiconjBy]
      calc (c : Γ ⧸ M) * u = ((c : Γ ⧸ M) * u * (c : Γ ⧸ M)⁻¹) * c := by group
        _ = u * c := by rw [h4]
    · -- `c u c⁻¹ = u⁻¹` is impossible
      exfalso
      have h3 : ((c * u * c⁻¹ : Γ) : Γ ⧸ M) * (u : Γ ⧸ M) = 1 := by
        apply tors _ p (hcu.mul_right (Commute.refl _)) hp
        rw [hcu.symm.mul_pow, hpq, hq, zpow_neg, zpow_natCast, inv_mul_cancel]
      have h4 := mul_eq_one_iff_eq_inv.1 h3
      rw [ev] at h4
      have h5 : Commute (u : Γ ⧸ M) ((c ^ 2 : Γ) : Γ ⧸ M) := by
        have h6 : (c : Γ ⧸ M) ^ 2 * u * ((c : Γ ⧸ M) ^ 2)⁻¹ = u := by
          calc (c : Γ ⧸ M) ^ 2 * u * ((c : Γ ⧸ M) ^ 2)⁻¹
              = c * ((c : Γ ⧸ M) * u * (c : Γ ⧸ M)⁻¹) * (c : Γ ⧸ M)⁻¹ := by
                simp only [sq]; group
            _ = c * (u : Γ ⧸ M)⁻¹ * (c : Γ ⧸ M)⁻¹ := by rw [h4]
            _ = ((c : Γ ⧸ M) * u * (c : Γ ⧸ M)⁻¹)⁻¹ := by group
            _ = u := by rw [h4, inv_inv]
        rw [Commute, SemiconjBy, QuotientGroup.mk_pow]
        calc (u : Γ ⧸ M) * (c : Γ ⧸ M) ^ 2
            = ((c : Γ ⧸ M) ^ 2 * u * ((c : Γ ⧸ M) ^ 2)⁻¹) * (c : Γ ⧸ M) ^ 2 := by rw [h6]
          _ = (c : Γ ⧸ M) ^ 2 * u := by group
      obtain ⟨p', hp', q', hpq'⟩ := H.commens hu h5
      rw [QuotientGroup.mk_pow, ← pow_mul] at hpq'
      have h7 : (u : Γ ⧸ M) ^ q' = ((u : Γ ⧸ M) ^ q')⁻¹ := by
        calc (u : Γ ⧸ M) ^ q' = c * (c : Γ ⧸ M) ^ (2 * p') * (c : Γ ⧸ M)⁻¹ := by
              rw [← hpq']; group
          _ = c * (u : Γ ⧸ M) ^ q' * (c : Γ ⧸ M)⁻¹ := by rw [hpq']
          _ = ((c : Γ ⧸ M) * u * (c : Γ ⧸ M)⁻¹) ^ q' := by rw [conj_zpow]
          _ = ((u : Γ ⧸ M) ^ q')⁻¹ := by rw [h4, inv_zpow]
      have h8 : (u : Γ ⧸ M) ^ (q' + q') = 1 := by
        rw [zpow_add]
        nth_rewrite 1 [h7]
        exact inv_mul_cancel _
      have h9 := inf u hu _ h8
      have h10 : q' = 0 := by omega
      rw [h10, zpow_zero, ← zpow_natCast] at hpq'
      have := inf c hc _ hpq'
      omega
  have c1 := comm g hg h1
  have c2 := comm h hh h2
  -- `g h g⁻¹ = u h` with `u` central, while `h ^ p` is a power of `u`
  obtain ⟨p, hp, q, hpq⟩ := H.commens hu c2.symm
  have e1 : (g : Γ ⧸ M) * h * (g : Γ ⧸ M)⁻¹ = u * h := by
    rw [hud]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group
  have e2 : (u : Γ ⧸ M) ^ p = 1 := by
    have e3 : ((u : Γ ⧸ M) * h) ^ p = (h : Γ ⧸ M) ^ p := by
      rw [← e1, _root_.conj_pow, hpq, (c1.zpow_right q).eq, mul_inv_cancel_right]
    rw [c2.symm.mul_pow] at e3
    exact mul_eq_right.1 e3
  rw [← zpow_natCast] at e2
  have := inf u hu _ e2
  omega

/-- For an action as in `LoxAct` with `M = N' ⊔ ⟨z⟩`, where `N'` is normal and `z` is central, of
infinite order modulo `N'`, elements that commute modulo `N' ⊔ ⟨z⟩` commute modulo `N'`. -/
private theorem z_part {N' : Subgroup Γ} [N'.Normal] {z : Γ} (hz : ∀ g, z * g = g * z)
    [(N' ⊔ zpowers z).Normal]
    (zinf : ∀ j : ℤ, z ^ j ∈ N' → j = 0) (H : LoxAct X (N' ⊔ zpowers z) n ρ y₀) {g h : Γ}
    (hc : g * h * g⁻¹ * h⁻¹ ∈ N' ⊔ zpowers z) : g * h * g⁻¹ * h⁻¹ ∈ N' := by
  have dec : ∀ w ∈ N' ⊔ zpowers z, ∃ i : ℤ, (w : Γ ⧸ N') = (z : Γ ⧸ N') ^ i := by
    intro w hw
    obtain ⟨m, hm, s, hs, rfl⟩ := mem_sup_of_normal_left.1 hw
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hs
    exact ⟨i, by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff m).2 hm, one_mul,
      QuotientGroup.mk_zpow]⟩
  have hzc : ∀ q : Γ ⧸ N', Commute (z : Γ ⧸ N') q := by
    intro q
    induction q using QuotientGroup.induction_on with | H q =>
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hz]
  -- a commutator `ζ ^ j` is trivial as soon as a positive power of `b` commutes with `a`
  have key : ∀ (a b : Γ ⧸ N') (j : ℤ) (p : ℕ), 0 < p → a * b * a⁻¹ * b⁻¹ = (z : Γ ⧸ N') ^ j →
      Commute a (b ^ p) → j = 0 := by
    intro a b j p hp hab hcp
    have e1 : a * b * a⁻¹ = (z : Γ ⧸ N') ^ j * b := by rw [← hab]; group
    have e2 : (a * b * a⁻¹) ^ p = b ^ p := by
      rw [_root_.conj_pow, hcp.eq, mul_inv_cancel_right]
    rw [e1, ((hzc b).zpow_left j).mul_pow] at e2
    have e3 := mul_eq_right.1 e2
    rw [← zpow_natCast, ← zpow_mul, ← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff] at e3
    have := zinf _ e3
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · omega
  obtain ⟨j, hj⟩ := dec _ hc
  have hj' : (g : Γ ⧸ N') * h * (g : Γ ⧸ N')⁻¹ * (h : Γ ⧸ N')⁻¹ = (z : Γ ⧸ N') ^ j := by
    rw [← hj]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  have hj0 : j = 0 := by
    by_cases hg : g ^ n ∈ N' ⊔ zpowers z
    · -- `g` is periodic
      obtain ⟨i, hi⟩ := dec _ hg
      have h1 : (h : Γ ⧸ N') * g * (h : Γ ⧸ N')⁻¹ * (g : Γ ⧸ N')⁻¹ = (z : Γ ⧸ N') ^ (-j) := by
        rw [zpow_neg, ← hj']; group
      have := key _ _ (-j) n H.pos h1 (by
        rw [← QuotientGroup.mk_pow, hi]; exact ((hzc _).zpow_left i).symm)
      omega
    · -- `g` has linear growth: `h` is commensurable to `g`
      have hcq : Commute (g : Γ ⧸ (N' ⊔ zpowers z)) (h : Γ ⧸ (N' ⊔ zpowers z)) := by
        have h1 := (QuotientGroup.eq_one_iff _).2 hc
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
        rw [Commute, SemiconjBy]
        calc (g : Γ ⧸ (N' ⊔ zpowers z)) * h = (g * h * (g : Γ ⧸ (N' ⊔ zpowers z))⁻¹ *
              (h : Γ ⧸ (N' ⊔ zpowers z))⁻¹) * (h * g) := by group
          _ = h * g := by rw [h1, one_mul]
      obtain ⟨p, hp, q, hpq⟩ := H.commens hg hcq
      rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_zpow] at hpq
      obtain ⟨i, hi⟩ := dec _ (QuotientGroup.eq.1 hpq.symm)
      refine key _ _ j p hp hj' ?_
      have h1 : (h : Γ ⧸ N') ^ p = (g : Γ ⧸ N') ^ q * (z : Γ ⧸ N') ^ i := by
        rw [← hi]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
          QuotientGroup.mk_zpow]; group
      rw [h1]
      exact ((Commute.refl _).zpow_right q).mul_right ((hzc _).zpow_left i).symm
  rw [hj0, zpow_zero] at hj
  exact (QuotientGroup.eq_one_iff _).1 hj

/-- **Commutation at every displacement**: let `δ ≥ 1`, let `N'` be normal and `z` central, of
infinite order modulo `N'`, and let the action satisfy `LoxAct` for `M = N' ⊔ ⟨z⟩`. Suppose that
`d(x, y) ≤ Br + d(x, g x) + d(y, g y)` for all points `x`, `y` and every `g ∉ M` with `gⁿ ∈ M`, and
that any two elements that move two points at distance at least `Ds` by at most `200 δ` commute
modulo `N'`. Then `g` and `h` commute modulo `N'` if `d(x, y) ≥ Ds + Br + 500 δ + 10 + 20 s` for
some points `x`, `y`, where `s` is the sum of the displacements of `x` and `y` under `g` and `h`. -/
theorem gen_comm (hδ : 1 ≤ δ) {N' : Subgroup Γ} [N'.Normal] {z : Γ} (hz : ∀ g, z * g = g * z)
    [(N' ⊔ zpowers z).Normal]
    (zinf : ∀ j : ℤ, z ^ j ∈ N' → j = 0) (H : LoxAct X (N' ⊔ zpowers z) n ρ y₀) (Br Ds : ℕ)
    (rot : ∀ (x y : X.V) (g : Γ), g ^ n ∈ N' ⊔ zpowers z → g ∉ N' ⊔ zpowers z →
      X.d x y ≤ Br + (X.d x (X.act g x) + X.d y (X.act g y)))
    (small : ∀ (x y : X.V) (g h : Γ), X.d x (X.act g x) ≤ 200 * δ → X.d y (X.act g y) ≤ 200 * δ →
      X.d x (X.act h x) ≤ 200 * δ → X.d y (X.act h y) ≤ 200 * δ → Ds ≤ X.d x y →
      g * h * g⁻¹ * h⁻¹ ∈ N') (x y : X.V) (g h : Γ)
    (hxy : Ds + Br + 500 * δ + 10 + 20 * (X.d x (X.act g x) + X.d y (X.act g y) +
      X.d x (X.act h x) + X.d y (X.act h y)) ≤ X.d x y) : g * h * g⁻¹ * h⁻¹ ∈ N' := by
  -- trivial elements and periodic elements
  have triv1 : ∀ a b : Γ, a ∈ N' ⊔ zpowers z ∨ b ∈ N' ⊔ zpowers z → a * b * a⁻¹ * b⁻¹ ∈ N' := by
    rintro a b (hab | hab)
    · exact comm_of_cosets inferInstance hz (a := 1) (b := b) (by group) (by simpa using hab)
        (by rw [inv_mul_cancel]; exact one_mem _)
    · exact comm_of_cosets inferInstance hz (a := a) (b := 1) (by group)
        (by rw [inv_mul_cancel]; exact one_mem _) (by simpa using hab)
  by_cases hgM : g ∈ N' ⊔ zpowers z
  · exact triv1 g h (Or.inl hgM)
  by_cases hhM : h ∈ N' ⊔ zpowers z
  · exact triv1 g h (Or.inr hhM)
  have hg : g ^ n ∉ N' ⊔ zpowers z := by
    intro hgn
    have := rot x y g hgn hgM
    omega
  have hh : h ^ n ∉ N' ⊔ zpowers z := by
    intro hhn
    have := rot x y h hhn hhM
    omega
  obtain ⟨q, q', hqq, hq⟩ := X.commutator_middle x y g h _ _ _ _ rfl rfl rfl rfl (by omega)
  obtain ⟨u1, u2⟩ := hq _ (Or.inl rfl)
  obtain ⟨v1, v2⟩ := hq _ (Or.inr (Or.inl rfl))
  obtain ⟨w1, w2⟩ := hq _ (Or.inr (Or.inr rfl))
  apply H.z_part hz zinf
  by_contra huM
  have hu : (g * h * g⁻¹ * h⁻¹) ^ n ∉ N' ⊔ zpowers z := by
    intro hun
    have := rot q q' _ hun huM
    omega
  have toQ : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ N' →
      Commute (a : Γ ⧸ (N' ⊔ zpowers z)) (b : Γ ⧸ (N' ⊔ zpowers z)) := by
    intro a b hab
    have h1 := (QuotientGroup.eq_one_iff _).2 (le_sup_left (a := N') (b := zpowers z) hab)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    rw [Commute, SemiconjBy]
    calc (a : Γ ⧸ (N' ⊔ zpowers z)) * b = (a * b * (a : Γ ⧸ (N' ⊔ zpowers z))⁻¹ *
          (b : Γ ⧸ (N' ⊔ zpowers z))⁻¹) * (b * a) := by group
      _ = b * a := by rw [h1, one_mul]
  exact H.commutator_absurd hg hh hu (toQ _ _ (small q q' _ _ u1 u2 v1 v2 (by omega)))
    (toQ _ _ (small q q' _ _ u1 u2 w1 w2 (by omega)))

end LoxAct

end MathlibExt.GroupTheory.SmallCancellation.Internal
