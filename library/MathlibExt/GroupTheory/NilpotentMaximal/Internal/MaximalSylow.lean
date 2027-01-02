/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.TwoGroups
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.NormalComplement
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.ClassFunctions
import Mathlib.GroupTheory.Focal
import Mathlib.Tactic

/-!
# Fusion and the dihedral centralizer
-/

namespace NilpotentMaximal.Internal

open Subgroup renaming
  mem_normalizer_fintype → mem_nz_of_conj

/-! ## Centralizers and fusion in the simple group -/

open Subgroup
open scoped commutatorElement

namespace TwoGrp

variable {G : Type} [Group G] [Finite G]

/-- The group is simple and nonabelian, and its Sylow 2-subgroup `S` is maximal among proper
subgroups. -/
public structure Max (S : Sylow 2 G) : Prop where
  /-- The ambient group is simple. -/
  simple : IsSimpleGroup G
  /-- Some two elements of the ambient group do not commute. -/
  na : ∃ a b : G, a * b ≠ b * a
  /-- The subgroup `S` is maximal among proper subgroups of the ambient group. -/
  coatom : IsCoatom (S : Subgroup G)

variable {S : Sylow 2 G}

/-- In a finite group with `Max S`, any element normalizing a nontrivial normal subgroup of `S`
lies in `S`. -/
public lemma Max.mem_of_normalize (H : Max S) {T : Subgroup G} (hT1 : T ≠ ⊥) (hTS : T ≤ S)
    (hn : ∀ g ∈ S, ∀ t ∈ T, g * t * g⁻¹ ∈ T) {g : G} (hg : ∀ t ∈ T, g * t * g⁻¹ ∈ T) : g ∈ S := by
  have h1 : (S : Subgroup G) ≤ PNilp.nz T := fun x hx ↦ mem_nz_of_conj (hn x hx)
  have h2 : PNilp.nz T ≠ ⊤ := by
    intro h
    have hTn : T.Normal := Subgroup.normalizer_eq_top_iff.mp h
    rcases H.simple.eq_bot_or_eq_top_of_normal T with h3 | h3
    · exact hT1 h3
    · rw [h3, top_le_iff] at hTS
      exact H.coatom.1 hTS
  have h3 : PNilp.nz T = S := (H.coatom.le_iff.mp h1).resolve_left h2
  have h4 : g ∈ PNilp.nz T := mem_nz_of_conj hg
  rw [h3] at h4
  exact h4

/-- In a finite group with `Max S`, any element commuting with a nonidentity central element of
`S` lies in `S`. -/
public lemma Max.mem_of_commute (H : Max S) {z : G} (hz1 : z ≠ 1) (hzS : z ∈ S)
    (hzc : ∀ g ∈ S, g * z = z * g) {g : G} (hg : g * z = z * g) : g ∈ S := by
  have key : ∀ g : G, g * z = z * g →
      ∀ t ∈ Subgroup.zpowers z, g * t * g⁻¹ ∈ Subgroup.zpowers z := by
    intro g hg t ht
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    rw [((show Commute g z from hg).zpow_right i).eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers z i
  exact H.mem_of_normalize (T := Subgroup.zpowers z) (by rwa [Ne, Subgroup.zpowers_eq_bot])
    (Subgroup.zpowers_le.mpr hzS) (fun g hg ↦ key g (hzc g hg)) (key g hg)

/-- In a finite group with `Max S`, any subgroup containing every `x⁻¹ * y` for elements
`x, y ∈ S` conjugate in the ambient group contains `S`. -/
public lemma Max.focal (H : Max S) {N : Subgroup G} (hN : ∀ x ∈ S, ∀ u : G, u * x * u⁻¹ ∈ S →
    x⁻¹ * (u * x * u⁻¹) ∈ N) : (S : Subgroup G) ≤ N := by
  have h1 : _root_.commutator G = ⊤ := by
    rcases H.simple.eq_bot_or_eq_top_of_normal (_root_.commutator G) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := H.na
      apply hab
      have h2 : ⁅a, b⁆ ∈ _root_.commutator G :=
        Subgroup.commutator_mem_commutator (mem_top a) (mem_top b)
      rw [h, Subgroup.mem_bot] at h2
      exact commutatorElement_eq_one_iff_mul_comm.mp h2
    · exact h
  have h2 := Subgroup.commutator_inf_eq_focalSubgroup S
  rw [h1, top_inf_eq] at h2
  rw [h2, Subgroup.focalSubgroup_def, Subgroup.closure_le]
  rintro g ⟨hg, x, hx, u, rfl⟩
  have h3 : u * x⁻¹ * u⁻¹ ∈ S := by
    have : u * x⁻¹ * u⁻¹ = x⁻¹ * ⁅x, u⁆ := by rw [commutatorElement_def]; group
    rw [this]
    exact mul_mem (inv_mem hx) hg
  have h4 := hN x⁻¹ (inv_mem hx) u h3
  have h5 : x⁻¹⁻¹ * (u * x⁻¹ * u⁻¹) = ⁅x, u⁆ := by rw [commutatorElement_def]; group
  rw [h5] at h4
  exact h4

/- Fusion of the elements that have a central involution as a power. -/
lemma Max.fusion_root (H : Max S) {z : G} (hz1 : z ≠ 1) (hzS : z ∈ S)
    (hzc : ∀ g ∈ S, g * z = z * g) {x u : G} {m : ℕ} (h1 : x ^ m = z)
    (h2 : (u * x * u⁻¹) ^ m = z) : u ∈ S := by
  refine H.mem_of_commute hz1 hzS hzc ?_
  have h3 : u * z * u⁻¹ = z := by rw [← h1, ← conj_pow, h2, h1]
  exact mul_inv_eq_iff_eq_mul.mp h3

end TwoGrp

/-! ## Calculations with a cyclic subgroup of index two -/

open Subgroup
open scoped commutatorElement

namespace TwoGrp

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G}

/- Dihedral and semidihedral data. -/
structure DD (S : Sylow 2 G) (k : ℕ) (r s : G) (c : ℤ) : Prop where
  hk : 3 ≤ k
  rS : r ∈ S
  sS : s ∈ S
  ord : orderOf r = 2 ^ k
  notMem : s ∉ Subgroup.zpowers r
  cover : ∀ g ∈ S, g ∈ Subgroup.zpowers r ∨ s * g ∈ Subgroup.zpowers r
  sq : s * s = 1
  conj : s * r * s⁻¹ = r ^ c
  odd : Odd c

variable {k : ℕ} {r s : G} {c : ℤ}

omit [Finite G] in
lemma zpow_eq_iff' (hr : orderOf r = 2 ^ k) {i j : ℤ} : r ^ i = r ^ j ↔ (2 ^ k : ℤ) ∣ i - j := by
  have := orderOf_dvd_sub_iff_zpow_eq_zpow (x := r) (a := i) (b := j)
  rw [hr] at this
  rw [← this]
  push_cast
  rfl

omit [Finite G] in
lemma zpow_one_iff' (hr : orderOf r = 2 ^ k) {i : ℤ} : r ^ i = 1 ↔ (2 ^ k : ℤ) ∣ i := by
  have := zpow_eq_iff' hr (i := i) (j := 0)
  rwa [zpow_zero, sub_zero] at this

omit [Finite G] in
/- Every nontrivial element of the cyclic group has the involution as a power. -/
lemma root_of_zpow (hr : orderOf r = 2 ^ k) {x : G} (hx : x ∈ Subgroup.zpowers r)
    (hx1 : x ≠ 1) : x ^ (orderOf x / 2) = r ^ 2 ^ (k - 1) := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h1 : orderOf (r ^ i) ∣ 2 ^ k := by
    rw [← hr]; exact orderOf_dvd_of_mem_zpowers hx
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj'
    exact hx1 (orderOf_eq_one_iff.mp hj')
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hk0 : k ≠ 0 := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hj', pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
  -- `y = x ^ 2 ^ j'` is an involution of the cyclic group
  have h2 : (r ^ i) ^ 2 ^ j' ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hj'] at this
    exact absurd (Nat.le_of_dvd (by positivity) this) (by
      rw [not_le]; exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self j'))
  have h3 : ((r ^ i) ^ 2 ^ j') ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← hj', pow_orderOf_eq_one]
  have h3' : r ^ (i * ((2 ^ j' : ℕ) : ℤ) * 2) = 1 := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_ofNat]; exact h3
  clear h3
  have h3 := h3'
  rw [← zpow_natCast, ← zpow_mul] at h2 ⊢
  rw [zpow_one_iff' hr] at h3
  rw [Ne, zpow_one_iff' hr] at h2
  rw [← zpow_natCast, zpow_eq_iff' hr]
  set m : ℤ := i * ((2 ^ j' : ℕ) : ℤ) with hm
  obtain ⟨t, ht⟩ := h3
  have ht' : m = 2 ^ k' * t := by
    have : m * 2 = 2 ^ k' * t * 2 := by
      rw [ht]; ring
    linarith
  rcases Int.even_or_odd t with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact absurd ⟨a, by rw [ht', ha]; ring⟩ h2
  · exact ⟨a, by rw [ht', ha]; push_cast; ring⟩

namespace DD

omit [Finite G] in
lemma conj_zpow (D : DD S k r s c) (i : ℤ) : s * r ^ i * s⁻¹ = r ^ (c * i) := by
  rw [← _root_.conj_zpow, D.conj, ← zpow_mul]

omit [Finite G] in
lemma sinv (D : DD S k r s c) : s⁻¹ = s := inv_eq_of_mul_eq_one_left D.sq

omit [Finite G] in
lemma swap (D : DD S k r s c) (i : ℤ) : r ^ i * s = s * r ^ (c * i) := by
  rw [← D.conj_zpow, D.sinv]
  calc r ^ i * s = s * s * r ^ i * s := by rw [D.sq, one_mul]
    _ = _ := by group

omit [Finite G] in
lemma mul_ss (D : DD S k r s c) (a b : ℤ) : s * r ^ a * (s * r ^ b) = r ^ (c * a + b) := by
  calc s * r ^ a * (s * r ^ b) = s * (r ^ a * s) * r ^ b := by group
    _ = s * s * r ^ (c * a) * r ^ b := by rw [D.swap]; group
    _ = _ := by rw [D.sq, one_mul, ← zpow_add]

omit [Finite G] in
lemma mul_rs (D : DD S k r s c) (a b : ℤ) : r ^ a * (s * r ^ b) = s * r ^ (c * a + b) := by
  rw [← mul_assoc, D.swap, mul_assoc, ← zpow_add]

omit [Finite G] in
lemma mul_sr (a b : ℤ) : s * r ^ a * r ^ b = s * r ^ (a + b) := by
  rw [mul_assoc, ← zpow_add]

omit [Finite G] in
lemma inv_s (D : DD S k r s c) (a : ℤ) : (s * r ^ a)⁻¹ = s * r ^ (c * (-a)) := by
  rw [mul_inv_rev, D.sinv, ← zpow_neg, D.swap]

omit [Finite G] in
lemma rep (D : DD S k r s c) {g : G} (hg : g ∈ S) : ∃ i : ℤ, g = r ^ i ∨ g = s * r ^ i := by
  rcases D.cover g hg with h | h
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨i, Or.inl hi.symm⟩
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨i, Or.inr (by rw [hi, ← mul_assoc, D.sq, one_mul])⟩

/- The subgroup of index two that contains the elements `s r ^ a` with `a` of the parity of
`ε`. -/
def N (D : DD S k r s c) (ε : ℤ) : Subgroup G where
  carrier := {g | ∃ i : ℤ, g = r ^ (2 * i) ∨ g = s * r ^ (2 * i + ε)}
  mul_mem' := by
    obtain ⟨m, hm⟩ := D.odd
    rintro g g' ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
    · exact ⟨i + j, Or.inl (by rw [← zpow_add]; ring_nf)⟩
    · exact ⟨c * i + j, Or.inr (by rw [D.mul_rs]; ring_nf)⟩
    · exact ⟨i + j, Or.inr (by rw [mul_sr]; ring_nf)⟩
    · exact ⟨c * i + j + (m + 1) * ε, Or.inl (by rw [D.mul_ss, hm]; ring_nf)⟩
  one_mem' := ⟨0, Or.inl (by simp)⟩
  inv_mem' := by
    obtain ⟨m, hm⟩ := D.odd
    rintro g ⟨i, rfl | rfl⟩
    · exact ⟨-i, Or.inl (by rw [← zpow_neg]; ring_nf)⟩
    · exact ⟨-c * i - (m + 1) * ε, Or.inr (by rw [D.inv_s, hm]; ring_nf)⟩

omit [Finite G] in
lemma r_notMem (D : DD S k r s c) (ε : ℤ) : r ∉ D.N ε := by
  rintro ⟨i, h | h⟩
  · have h1 : r ^ (1 : ℤ) = r ^ (2 * i) := by rw [zpow_one]; exact h
    rw [zpow_eq_iff' D.ord] at h1
    have h2 : (2 : ℤ) ∣ 2 ^ k := dvd_pow_self 2 (by have := D.hk; omega)
    have h3 := h2.trans h1
    omega
  · apply D.notMem
    have : s = r * r ^ (-(2 * i + ε)) := by
      have h1 : r * r ^ (-(2 * i + ε)) = s * r ^ (2 * i + ε) * r ^ (-(2 * i + ε)) := by rw [← h]
      rw [h1, mul_sr, add_neg_cancel, zpow_zero, mul_one]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_zpowers r) (Subgroup.zpow_mem_zpowers r _)

omit [Finite G] in
/- Commutators inside `S` are even powers of `r`. -/
lemma comm_mem (D : DD S k r s c) {x u : G} (hx : x ∈ S) (hu : u ∈ S) :
    ∃ i : ℤ, x⁻¹ * (u * x * u⁻¹) = r ^ (2 * i) := by
  obtain ⟨m, hm⟩ := D.odd
  obtain ⟨i, rfl | rfl⟩ := D.rep hx <;> obtain ⟨j, rfl | rfl⟩ := D.rep hu
  · exact ⟨0, by rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]; ring_nf⟩
  · refine ⟨m * i, ?_⟩
    have h1 : s * r ^ j * r ^ i * (s * r ^ j)⁻¹ = s * (r ^ j * r ^ i * (r ^ j)⁻¹) * s⁻¹ := by group
    rw [h1, ← zpow_neg r j, ← zpow_add, ← zpow_add, D.conj_zpow, ← zpow_neg r i, ← zpow_add, hm]
    ring_nf
  · refine ⟨m * j, ?_⟩
    rw [D.inv_s, ← zpow_neg, D.mul_rs, mul_sr, D.mul_ss]
    have hc2 : r ^ (c * (c * -i) + (c * j + i + -j)) = r ^ ((c - 1) * j) := by
      have h1 : r ^ (c * (c * i)) = r ^ i := by
        rw [← D.conj_zpow, ← D.conj_zpow]
        rw [D.sinv]
        calc s * (s * r ^ i * s) * s = (s * s) * r ^ i * (s * s) := by group
          _ = r ^ i := by rw [D.sq, one_mul, mul_one]
      have h2 : c * (c * -i) + (c * j + i + -j) = -(c * (c * i)) + (i + (c - 1) * j) := by ring
      rw [h2, zpow_add, zpow_neg, h1, zpow_add]; group
    rw [hc2, hm]; ring_nf
  · refine ⟨m * i + c * m * j, ?_⟩
    rw [D.inv_s, D.inv_s, D.mul_ss, D.mul_rs, D.mul_ss]
    have h1 : ∀ i : ℤ, r ^ (c * (c * i)) = r ^ i := by
      intro i
      rw [← D.conj_zpow, ← D.conj_zpow]
      rw [D.sinv]
      calc s * (s * r ^ i * s) * s = (s * s) * r ^ i * (s * s) := by group
        _ = r ^ i := by rw [D.sq, one_mul, mul_one]
    have h2 : c * (c * -i) + (c * (c * j + i) + c * -j) =
        c * (c * (-i)) + (c * (c - 1) * j + c * i) := by
      ring
    rw [h2, zpow_add, h1, ← zpow_add, hm]; ring_nf

omit [Finite G] in
lemma z_mem_center (D : DD S k r s c) : ∀ g ∈ S, g * r ^ 2 ^ (k - 1) = r ^ 2 ^ (k - 1) * g := by
  have hk := D.hk
  have hpow : (2 ^ k : ℤ) = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hz : r ^ 2 ^ (k - 1) = r ^ ((2 : ℤ) ^ (k - 1)) := by
    rw [← zpow_natCast]; congr 1
  intro g hg
  rw [hz]
  obtain ⟨m, hm⟩ := D.odd
  obtain ⟨i, rfl | rfl⟩ := D.rep hg
  · rw [← zpow_add, ← zpow_add, add_comm]
  · rw [mul_sr, D.mul_rs]
    congr 1
    rw [zpow_eq_iff' D.ord]
    exact ⟨-m, by rw [hm, hpow]; ring⟩

omit [Finite G] in
lemma z_ne (D : DD S k r s c) : r ^ 2 ^ (k - 1) ≠ 1 := by
  have hk := D.hk
  intro h
  have := orderOf_dvd_of_pow_eq_one h
  rw [D.ord] at this
  exact absurd (Nat.le_of_dvd (by positivity) this) (by
    rw [not_le]; exact Nat.pow_lt_pow_right one_lt_two (by omega))

omit [Finite G] in
lemma z_mem (D : DD S k r s c) : r ^ 2 ^ (k - 1) ∈ S := pow_mem D.rS _

/- Fusion of the nontrivial elements of the cyclic group is controlled by `S`. -/
lemma mem_of_conj (D : DD S k r s c) (H : Max S) {x u : G}
    (hx : x ^ (orderOf x / 2) = r ^ 2 ^ (k - 1))
    (hy : (u * x * u⁻¹) ^ (orderOf (u * x * u⁻¹) / 2) = r ^ 2 ^ (k - 1)) : u ∈ S := by
  refine H.fusion_root D.z_ne D.z_mem D.z_mem_center hx ?_
  rwa [← MulAut.conj_apply, MulEquiv.orderOf_eq] at hy

end DD

end TwoGrp

/-! ## Burnside's fusion lemma for abelian Sylow subgroups and the focal subgroup theorem -/

open Subgroup
open scoped commutatorElement

namespace TwoGrp

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {k : ℕ} {r s : G} {c : ℤ}

omit [Finite G] in
/-- Under `Max S`, the Sylow 2-subgroup `S` is nontrivial. -/
public lemma Max.ne_bot (H : Max S) : (S : Subgroup G) ≠ ⊥ := by
  intro h
  obtain ⟨a, b, hab⟩ := H.na
  have ha : a ≠ 1 := by rintro rfl; exact hab (by group)
  have h1 : (⊥ : Subgroup G) < Subgroup.zpowers a := by
    rw [bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]; exact ha
  have h2 : Subgroup.zpowers a = ⊤ := H.coatom.2 (Subgroup.zpowers a) (by rw [h]; exact h1)
  have hb : b ∈ Subgroup.zpowers a := by rw [h2]; exact mem_top b
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact hab ((Commute.refl a).zpow_right i).eq

/-- In a finite group with `Max S`, any element conjugating `S` into itself lies in `S`. -/
public lemma Max.mem_of_normalizer (H : Max S) {g : G} (hg : ∀ x ∈ S, g * x * g⁻¹ ∈ S) : g ∈ S :=
  H.mem_of_normalize H.ne_bot le_rfl
    (fun _ hu _ hx ↦ (S : Subgroup G).mul_mem ((S : Subgroup G).mul_mem hu hx)
      ((S : Subgroup G).inv_mem hu)) hg

/- `S` is not abelian. -/
lemma Max.not_comm (H : Max S) (hc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) : False := by
  apply H.ne_bot
  rw [eq_bot_iff]
  refine H.focal fun x hx u hu ↦ ?_
  have hcomm : IsMulCommutative S := ⟨⟨fun a b ↦ Subtype.ext (hc a a.2 b b.2)⟩⟩
  have e : u⁻¹⁻¹ * x * u⁻¹ = u * x * u⁻¹ := by group
  obtain ⟨n, hn, h1⟩ := S.conj_eq_normalizer_conj_of_mem x u⁻¹ hx (by rw [e]; exact hu)
  have hnS : n ∈ S := by
    refine H.mem_of_normalizer fun y hy ↦ ?_
    exact (Subgroup.mem_normalizer_iff.mp hn y).mp hy
  rw [e] at h1
  rw [h1, mul_assoc, hc x hx n hnS, inv_mul_cancel_left, inv_mul_cancel]
  exact Subgroup.one_mem _

/- If every nontrivial element of `S` has the same central involution as a power, there is a
contradiction (cyclic and quaternion groups). -/
lemma Max.not_root (H : Max S) {z : G} (hz1 : z ≠ 1) (hzS : z ∈ S)
    (hzc : ∀ g ∈ S, g * z = z * g) (hroot : ∀ x ∈ S, x ≠ 1 → x ^ (orderOf x / 2) = z) : False := by
  apply H.ne_bot
  refine PNilp.eq_bot_of_le_commutator (p := 2) S.isPGroup le_rfl (H.focal fun x hx u hu ↦ ?_)
  by_cases hx1 : x = 1
  · rw [hx1]
    have : (1 : G)⁻¹ * (u * 1 * u⁻¹) = 1 := by group
    rw [this]; exact Subgroup.one_mem _
  have h1 : u * x * u⁻¹ ≠ 1 := by
    intro h
    apply hx1
    have : x = u⁻¹ * (u * x * u⁻¹) * u := by group
    rw [this, h]; group
  have h2 := hroot _ hu h1
  rw [← MulAut.conj_apply, MulEquiv.orderOf_eq] at h2
  have h3 := H.fusion_root hz1 hzS hzc (hroot x hx hx1) h2
  have h4 : x⁻¹ * (u * x * u⁻¹) = ⁅x⁻¹, u⁆ := by rw [commutatorElement_def]; group
  rw [h4]
  exact Subgroup.commutator_mem_commutator (inv_mem hx) h3

namespace DD

omit [Finite G] in
/- An element of `S` is a root of the central involution or it is an involution `s r ^ i`. -/
lemma cases (D : DD S k r s c) {x : G} (hx : x ∈ S) (hx1 : x ≠ 1) :
    x ^ (orderOf x / 2) = r ^ 2 ^ (k - 1) ∨ (x * x = 1 ∧ ∃ i : ℤ, x = s * r ^ i) := by
  obtain ⟨i, rfl | rfl⟩ := D.rep hx
  · exact Or.inl (root_of_zpow D.ord (Subgroup.zpow_mem_zpowers r i) hx1)
  · by_cases h2 : s * r ^ i * (s * r ^ i) = 1
    · exact Or.inr ⟨h2, i, rfl⟩
    · left
      -- the square is a nontrivial element of the cyclic group
      set x := s * r ^ i with hx'
      have h3 : x ^ 2 ∈ Subgroup.zpowers r := by
        rw [pow_two, hx', D.mul_ss]; exact Subgroup.zpow_mem_zpowers r _
      have h4 := root_of_zpow D.ord h3 (by rwa [pow_two])
      have h5 : 2 ∣ orderOf x := by
        obtain ⟨m, hm⟩ := S.isPGroup ⟨x, hx⟩
        have h6 : x ^ 2 ^ m = 1 := congrArg Subtype.val hm
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h6)
        rw [hj]
        refine dvd_pow_self 2 fun h ↦ hx1 ?_
        rw [h, pow_zero] at hj
        exact orderOf_eq_one_iff.mp hj
      rw [orderOf_pow' x two_ne_zero, Nat.gcd_eq_right h5, ← pow_mul] at h4
      have h6 : 2 ∣ orderOf x / 2 := by
        obtain ⟨m, hm⟩ := S.isPGroup ⟨x, hx⟩
        have h6 : x ^ 2 ^ m = 1 := congrArg Subtype.val hm
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h6)
        have hj2 : 2 ≤ j := by
          by_contra hcon
          have : j = 0 ∨ j = 1 := by omega
          rcases this with h | h <;> rw [h] at hj
          · exact hx1 (orderOf_eq_one_iff.mp (by simpa using hj))
          · apply h2
            have := pow_orderOf_eq_one x
            rw [hj, pow_one, pow_two] at this
            exact this
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        rw [hj]
        exact ⟨2 ^ j', by rw [pow_add]; omega⟩
      rw [Nat.mul_div_cancel' h6] at h4
      exact h4

omit [Finite G] in
lemma even_mem_N (D : DD S k r s c) (ε i : ℤ) : r ^ (2 * i) ∈ D.N ε := ⟨i, Or.inl rfl⟩

omit [Finite G] in
lemma z_even (D : DD S k r s c) : ∃ i : ℤ, r ^ 2 ^ (k - 1) = r ^ (2 * i) := by
  have hk := D.hk
  refine ⟨2 ^ (k - 2), ?_⟩
  rw [← zpow_natCast]
  congr 1
  push_cast
  rw [← pow_succ']
  congr 1; omega

/- The focal argument: a subgroup that contains the even powers of `r` contains `S` if it
contains the quotients of conjugate involutions. -/
lemma focal (D : DD S k r s c) (H : Max S) {N : Subgroup G} (hN : ∀ i : ℤ, r ^ (2 * i) ∈ N)
    (hinv : ∀ x ∈ S, ∀ u : G, u * x * u⁻¹ ∈ S → x * x = 1 → x ≠ 1 → x⁻¹ * (u * x * u⁻¹) ∈ N) :
    (S : Subgroup G) ≤ N := by
  refine H.focal fun x hx u hu ↦ ?_
  by_cases hx1 : x = 1
  · rw [hx1]
    have : (1 : G)⁻¹ * (u * 1 * u⁻¹) = 1 := by group
    rw [this]; exact N.one_mem
  by_cases hx2 : x * x = 1
  · exact hinv x hx u hu hx2 hx1
  have h1 : u * x * u⁻¹ ≠ 1 := by
    intro h
    apply hx1
    have : x = u⁻¹ * (u * x * u⁻¹) * u := by group
    rw [this, h]; group
  have h2 : u * x * u⁻¹ * (u * x * u⁻¹) ≠ 1 := by
    intro h
    apply hx2
    have : x * x = u⁻¹ * (u * x * u⁻¹ * (u * x * u⁻¹)) * u := by group
    rw [this, h]; group
  have e1 := (D.cases hx hx1).resolve_right fun h ↦ hx2 h.1
  have e2 := (D.cases hu h1).resolve_right fun h ↦ h2 h.1
  obtain ⟨i, hi⟩ := D.comm_mem hx (D.mem_of_conj H e1 e2)
  rw [hi]; exact hN i

omit [Finite G] in
lemma mem_zpowers_involution (D : DD S k r s c) {x : G} (hx : x ∈ Subgroup.zpowers r)
    (h2 : x * x = 1) (h1 : x ≠ 1) : x = r ^ 2 ^ (k - 1) := by
  have h3 := root_of_zpow D.ord hx h1
  have h4 : orderOf x = 2 := orderOf_eq_prime (p := 2) (by rw [pow_two, h2]) h1
  rw [h4] at h3
  simpa using h3

/- The semidihedral case is impossible. -/
lemma not_semidihedral (D : DD S k r s c) (H : Max S)
    (hc : (4 : ℤ) ∣ c - 3 ∧ (2 ^ (k - 1) : ℤ) ∣ c + 1 ∧
    ¬ (2 ^ k : ℤ) ∣ c + 1) : False := by
  have hpow : (2 ^ k : ℤ) = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; have := D.hk; omega
  -- the involutions of `S` lie in `N 0`
  have key : ∀ x ∈ S, x * x = 1 → x ≠ 1 → x ∈ D.N 0 := by
    intro x hx h2 h1
    obtain ⟨i, rfl | rfl⟩ := D.rep hx
    · obtain ⟨j, hj⟩ := D.z_even
      rw [D.mem_zpowers_involution (Subgroup.zpow_mem_zpowers r i) h2 h1, hj]
      exact D.even_mem_N 0 j
    · rw [D.mul_ss, zpow_one_iff' D.ord] at h2
      obtain ⟨t, ht⟩ := hc.2.1
      have htodd : Odd t := by
        by_contra hcon
        rw [Int.not_odd_iff_even] at hcon
        obtain ⟨m, hm⟩ := hcon
        exact hc.2.2 ⟨m, by rw [ht, hm, hpow]; ring⟩
      have h3 : c * i + i = 2 ^ (k - 1) * (t * i) := by linear_combination i * ht
      rw [h3, hpow, mul_comm (2 : ℤ)] at h2
      have h4 : (2 : ℤ) ∣ t * i := Int.dvd_of_mul_dvd_mul_left (by positivity) h2
      have h5 : Even i := by
        rcases Int.even_mul.mp (even_iff_two_dvd.mpr h4) with h | h
        · exact absurd h (Int.not_even_iff_odd.mpr htodd)
        · exact h
      obtain ⟨m, hm⟩ := h5
      exact ⟨m, Or.inr (by rw [hm]; ring_nf)⟩
  have h1 := D.focal H (N := D.N 0) (D.even_mem_N 0) fun x hx u hu h2 h1 ↦ by
    refine (D.N 0).mul_mem ((D.N 0).inv_mem (key x hx h2 h1)) (key _ hu ?_ ?_)
    · have : u * x * u⁻¹ * (u * x * u⁻¹) = u * (x * x) * u⁻¹ := by group
      rw [this, h2]; group
    · intro h
      apply h1
      have : x = u⁻¹ * (u * x * u⁻¹) * u := by group
      rw [this, h]; group
  exact D.r_notMem 0 (h1 D.rS)

/- In the dihedral case all involutions are conjugate. -/
lemma isConj_involution (D : DD S k r s c) (H : Max S) (hc : (2 ^ k : ℤ) ∣ c + 1) {t : G}
    (ht2 : t * t = 1) (ht1 : t ≠ 1) : IsConj (r ^ 2 ^ (k - 1)) t := by
  by_contra hcon
  -- move `t` into `S`
  have htp : IsPGroup 2 (Subgroup.zpowers t) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by rw [pow_two, ht2]) ht1, pow_one]
  obtain ⟨S', hS'⟩ := htp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S' S
  have hgt : g * t * g⁻¹ ∈ S := by
    have h1 : g * t * g⁻¹ ∈ g • S' := by
      rw [← SetLike.mem_coe, Sylow.coe_smul]
      exact ⟨t, hS' (Subgroup.mem_zpowers t), rfl⟩
    rwa [hg] at h1
  set w := g * t * g⁻¹ with hw
  have hwt : IsConj t w := isConj_iff.mpr ⟨g, rfl⟩
  have hw2 : w * w = 1 := by
    have : w * w = g * (t * t) * g⁻¹ := by rw [hw]; group
    rw [this, ht2]; group
  have hw1 : w ≠ 1 := by
    intro h
    apply ht1
    have : t = g⁻¹ * w * g := by rw [hw]; group
    rw [this, h]; group
  have hzw : ¬ IsConj (r ^ 2 ^ (k - 1)) w := fun h ↦ hcon (h.trans hwt.symm)
  obtain ⟨m, hm⟩ := D.odd
  -- `w = s r ^ i`
  obtain ⟨i, hi⟩ : ∃ i : ℤ, w = s * r ^ i := by
    obtain ⟨i, hi | hi⟩ := D.rep hgt
    · exfalso
      apply hzw
      rw [D.mem_zpowers_involution (by rw [hi]; exact Subgroup.zpow_mem_zpowers r i) hw2 hw1]
    · exact ⟨i, hi⟩
  -- elements `s r ^ j` with `j` of the same parity are conjugate
  have hpar : ∀ j j' : ℤ, IsConj (s * r ^ j) (s * r ^ (j + 2 * j')) := by
    intro j j'
    refine isConj_iff.mpr ⟨r ^ (-j'), ?_⟩
    rw [D.mul_rs, ← zpow_neg, mul_sr]
    congr 1
    rw [zpow_eq_iff' D.ord]
    obtain ⟨q, hq⟩ := hc
    exact ⟨-(q * j'), by linear_combination (-j') * hq⟩
  -- conjugates of involutions
  have hconj1 : ∀ x u : G, x ≠ 1 → u * x * u⁻¹ ≠ 1 := by
    intro x u h1 h
    apply h1
    have : x = u⁻¹ * (u * x * u⁻¹) * u := by group
    rw [this, h]; group
  have hconj2 : ∀ x u : G, x * x = 1 → u * x * u⁻¹ * (u * x * u⁻¹) = 1 := by
    intro x u h2
    have : u * x * u⁻¹ * (u * x * u⁻¹) = u * (x * x) * u⁻¹ := by group
    rw [this, h2]; group
  have hss : ∀ a b : ℤ, (s * r ^ a)⁻¹ * (s * r ^ b) = r ^ (b - a) := by
    intro a b
    have : (s * r ^ a)⁻¹ * (s * r ^ b) = (r ^ a)⁻¹ * r ^ b := by group
    rw [this, ← zpow_neg, ← zpow_add]; ring_nf
  by_cases ht' : IsConj (r ^ 2 ^ (k - 1)) (s * r ^ (i + 1))
  · -- the other class is conjugate to the central involution
    have hclass : ∀ x ∈ S, x * x = 1 → x ≠ 1 → (x ∈ D.N (i + 1) ∧ IsConj (r ^ 2 ^ (k - 1)) x) ∨
        ∃ j : ℤ, x = s * r ^ (i + 2 * j) := by
      intro x hx h2 h1
      obtain ⟨j, hj | hj⟩ := D.rep hx
      · left
        have h3 := D.mem_zpowers_involution (by rw [hj]; exact Subgroup.zpow_mem_zpowers r j) h2 h1
        obtain ⟨j', hj'⟩ := D.z_even
        rw [h3]
        exact ⟨by rw [hj']; exact D.even_mem_N _ j', IsConj.refl _⟩
      · rcases Int.even_or_odd (j - i) with ⟨a, ha⟩ | ⟨a, ha⟩
        · right; exact ⟨a, by rw [hj]; congr 2; linarith⟩
        · left
          have h3 : j = i + 1 + 2 * a := by linarith
          refine ⟨⟨a, Or.inr (by rw [hj, h3]; ring_nf)⟩, ?_⟩
          rw [hj, h3]
          exact ht'.trans (hpar _ _)
    have h1 := D.focal H (N := D.N (i + 1)) (D.even_mem_N _) fun x hx u hu h2 h1 ↦ by
      rcases hclass x hx h2 h1 with ⟨h3, h4⟩ | ⟨a, ha⟩ <;>
        rcases hclass _ hu (hconj2 x u h2) (hconj1 x u h1) with ⟨h5, h6⟩ | ⟨b, hb⟩
      · exact (D.N _).mul_mem ((D.N _).inv_mem h3) h5
      · exfalso
        apply hzw
        have h7 : IsConj x (u * x * u⁻¹) := isConj_iff.mpr ⟨u, rfl⟩
        rw [hb] at h7
        rw [hi]
        exact (h4.trans h7).trans (hpar i b).symm
      · exfalso
        apply hzw
        have h7 : IsConj x (u * x * u⁻¹) := isConj_iff.mpr ⟨u, rfl⟩
        have h8 : IsConj (r ^ 2 ^ (k - 1)) x := h6.trans h7.symm
        rw [ha] at h8
        rw [hi]
        exact h8.trans (hpar i a).symm
      · rw [hb, ha, hss]
        have : i + 2 * b - (i + 2 * a) = 2 * (b - a) := by ring
        rw [this]; exact D.even_mem_N _ _
    exact D.r_notMem _ (h1 D.rS)
  · -- no element `s r ^ j` is conjugate to the central involution
    have hall : ∀ j : ℤ, ¬ IsConj (r ^ 2 ^ (k - 1)) (s * r ^ j) := by
      intro j h
      rcases Int.even_or_odd (j - i) with ⟨a, ha⟩ | ⟨a, ha⟩
      · apply hzw
        rw [hi]
        have h3 : j = i + 2 * a := by linarith
        rw [h3] at h
        exact h.trans (hpar i a).symm
      · apply ht'
        have h3 : j = i + 1 + 2 * a := by linarith
        rw [h3] at h
        exact h.trans (hpar (i + 1) a).symm
    have h1 := D.focal H (N := Subgroup.zpowers r) (fun i ↦ Subgroup.zpow_mem_zpowers r _)
      fun x hx u hu h2 h1 ↦ by
      have h7 : IsConj x (u * x * u⁻¹) := isConj_iff.mpr ⟨u, rfl⟩
      obtain ⟨a, ha | ha⟩ := D.rep hx <;> obtain ⟨b, hb | hb⟩ := D.rep hu
      · rw [ha] at hb ⊢
        rw [hb]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers r _))
          (Subgroup.zpow_mem_zpowers r _)
      · exfalso
        have h3 := D.mem_zpowers_involution (by rw [ha]; exact Subgroup.zpow_mem_zpowers r a) h2 h1
        apply hall b
        rw [← hb, ← h3]; exact h7
      · exfalso
        have h3 := D.mem_zpowers_involution (by rw [hb]; exact Subgroup.zpow_mem_zpowers r b)
          (hconj2 x u h2) (hconj1 x u h1)
        apply hall a
        rw [← ha, ← h3]; exact h7.symm
      · rw [hb, ha, hss]; exact Subgroup.zpow_mem_zpowers r _
    exact D.notMem (h1 D.sS)

end DD

end TwoGrp

/-! ## The dihedral centralizer -/

open Subgroup
open scoped commutatorElement

namespace TwoGrp

variable {G : Type} [Group G] [Fintype G] {S : Sylow 2 G}

omit [Fintype G] in
/-- In a finite group with `Max S`, if `S` has no normal four-group then `Setup r s (2 ^ k)` holds
for some `k, r, s` with `4 * 2 ^ k` not dividing the group order. -/
public theorem Max.exists_setup [Finite G] (H : Max S) (h4 : NoFour S) :
    ∃ (k : ℕ) (r s : G), DihedralOrder.Setup r s (2 ^ k) ∧ ¬ 4 * 2 ^ k ∣ Nat.card G := by
  rcases classify S.isPGroup h4 with hcyc | ⟨k, r', s', hk2, hr', hs', hcov', hrel⟩
  · exfalso
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    refine H.not_comm fun a ha b hb ↦ ?_
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨a, ha⟩)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨b, hb⟩)
    have h1 : (⟨a, ha⟩ : S) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := by
      rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
    exact congrArg Subtype.val h1
  -- transfer the relations to the whole group
  set r : G := Subtype.val r' with hr
  set s : G := Subtype.val s' with hs
  have hord : orderOf r = 2 ^ k := by rw [hr, Subgroup.orderOf_coe, hr']
  have hzp : ∀ g : S, (g : G) ∈ Subgroup.zpowers r ↔ g ∈ Subgroup.zpowers r' := by
    intro g
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h
      exact Subgroup.mem_zpowers_iff.mpr ⟨i, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hi)⟩
    · intro h
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h
      exact Subgroup.mem_zpowers_iff.mpr ⟨i, by rw [← hi, Subgroup.coe_zpow]⟩
  have hnot : s ∉ Subgroup.zpowers r := fun h ↦ hs' ((hzp s').mp h)
  have hcov : ∀ g ∈ S, g ∈ Subgroup.zpowers r ∨ s * g ∈ Subgroup.zpowers r := by
    intro g hg
    rcases hcov' ⟨g, hg⟩ with h | h
    · exact Or.inl ((hzp ⟨g, hg⟩).mpr h)
    · exact Or.inr ((hzp (s' * ⟨g, hg⟩)).mpr h)
  have hpow : (2 ^ k : ℤ) = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rcases hrel with ⟨h1, h2⟩ | ⟨hk3, h1, h2⟩ | ⟨hk3, h1, h2⟩
  · -- generalized quaternion
    exfalso
    have h1' : s * s = r ^ 2 ^ (k - 1) := by
      have := congrArg (Subtype.val : S → G) h1
      simpa using this
    have h2' : s * r * s⁻¹ = r⁻¹ := by
      have := congrArg (Subtype.val : S → G) h2
      simpa using this
    have hconj : ∀ i : ℤ, s * r ^ i * s⁻¹ = r ^ (-i) := by
      intro i
      rw [← conj_zpow, h2', inv_zpow, zpow_neg]
    set z := r ^ 2 ^ (k - 1) with hz
    have hz1 : z ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hord] at this
      exact absurd (Nat.le_of_dvd (by positivity) this) (by
        rw [not_le]; exact Nat.pow_lt_pow_right one_lt_two (by omega))
    have hzz : z = r ^ ((2 : ℤ) ^ (k - 1)) := by
      rw [hz, ← zpow_natCast]; congr 1
    have hzinv : r ^ (-(2 : ℤ) ^ (k - 1)) = z := by
      rw [hzz, zpow_eq_iff' hord]; exact ⟨-1, by rw [hpow]; ring⟩
    have hsz : s * z * s⁻¹ = z := by rw [hzz, hconj, hzinv, hzz]
    have hrep : ∀ g ∈ S, ∃ i : ℤ, g = r ^ i ∨ g = s⁻¹ * r ^ i := by
      intro g hg
      rcases hcov g hg with h | h
      · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h
        exact ⟨i, Or.inl hi.symm⟩
      · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h
        exact ⟨i, Or.inr (by rw [hi]; group)⟩
    have hrz : ∀ i : ℤ, r ^ i * z = z * r ^ i := by
      intro i; rw [hzz, ← zpow_add, ← zpow_add, add_comm]
    have hsz' : s⁻¹ * z = z * s⁻¹ := by
      calc s⁻¹ * z = s⁻¹ * (s * z * s⁻¹) := by rw [hsz]
        _ = z * s⁻¹ := by group
    refine H.not_root hz1 (pow_mem r'.2 _) ?_ ?_
    · intro g hg
      obtain ⟨i, rfl | rfl⟩ := hrep g hg
      · exact hrz i
      · rw [mul_assoc, hrz, ← mul_assoc, hsz', mul_assoc]
    · intro x hx hx1
      obtain ⟨i, hi | hi⟩ := hrep x hx
      · exact root_of_zpow hord (by rw [hi]; exact Subgroup.zpow_mem_zpowers r i) hx1
      · -- the square is the central involution
        have h3 : x * x = z := by
          have h4 : s⁻¹ * r ^ i * s = r ^ (-i) := by
            have := hconj (-i)
            rw [neg_neg] at this
            rw [← this]; group
          have h5 : z⁻¹ = z := by
            conv_rhs => rw [← hzinv]
            rw [hzz, ← zpow_neg]
          calc x * x = s⁻¹ * r ^ i * s * (s * s)⁻¹ * r ^ i := by rw [hi]; group
            _ = r ^ (-i) * (z * r ^ i) := by rw [h4, h1', h5, mul_assoc]
            _ = r ^ (-i) * (r ^ i * z) := by rw [hrz]
            _ = z := by rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        have h4 : orderOf x = 4 := by
          have h5 : x ^ 2 ^ 1 ≠ 1 := by rw [pow_one, sq, h3]; exact hz1
          have h6 : x ^ 2 ^ 2 = 1 := by
            have : x ^ 2 ^ 2 = (x * x) * (x * x) := by
              rw [show 2 ^ 2 = 2 * 2 by norm_num, pow_mul, sq, sq]
            rw [this, h3, hzz, ← zpow_add, zpow_one_iff' hord, hpow]
            exact ⟨1, by ring⟩
          exact orderOf_eq_prime_pow h5 h6
        rw [h4]
        rw [show 4 / 2 = 2 by norm_num, sq, h3]
  · -- dihedral
    have h1' : s * s = 1 := by
      have := congrArg (Subtype.val : S → G) h1
      simpa using this
    have h2' : s * r * s⁻¹ = r⁻¹ := by
      have := congrArg (Subtype.val : S → G) h2
      simpa using this
    have D : DD S k r s (-1) := ⟨hk3, r'.2, s'.2, hord, hnot, hcov, h1', by
      rw [h2', zpow_neg_one], ⟨-1, by norm_num⟩⟩
    have hh : 2 ^ k / 2 = 2 ^ (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
    refine ⟨k, r, s, ⟨?_, ?_, hord, h1', h2', hnot, ?_, ?_⟩, ?_⟩
    · calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk3
    · rw [show 4 = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hk2
    · intro u i l hi hul
      refine hcov u (D.mem_of_conj H (x := r ^ i) (root_of_zpow hord
        (Subgroup.zpow_mem_zpowers r i) ?_) (root_of_zpow hord ?_ ?_))
      · intro h; exact hi (by push_cast; exact (zpow_one_iff' hord).mp h)
      · rw [hul]; exact Subgroup.zpow_mem_zpowers r l
      · intro h
        apply hi
        push_cast
        rw [← zpow_one_iff' hord]
        have : r ^ i = u⁻¹ * (u * r ^ i * u⁻¹) * u := by group
        rw [this, h]; group
    · intro t ht2 ht1
      rw [hh]
      exact D.isConj_involution H (by norm_num) ht2 ht1
    · intro hd
      -- the order of `S` is `2 * 2 ^ k`
      have h3 : (Subgroup.zpowers r).relIndex S ∣ 2 := by
        rw [Subgroup.relIndex_dvd_two_iff']
        exact ⟨s, s'.2, fun b hb ↦ (hcov b hb).symm⟩
      have h4 := Subgroup.relIndex_mul_card (Subgroup.zpowers r) (S : Subgroup G)
      rw [inf_eq_left.mpr (Subgroup.zpowers_le.mpr r'.2), Nat.card_zpowers, hord] at h4
      have h5 : Nat.card S ≤ 2 * 2 ^ k := by
        have h6 : Nat.card (S : Subgroup G) ≤ 2 * 2 ^ k := by
          rw [← h4]; exact Nat.mul_le_mul_right _ (Nat.le_of_dvd two_pos h3)
        exact h6
      have h7 := S.card_eq_multiplicity
      have h8 : k + 2 ≤ (Nat.card G).factorization 2 := by
        rw [← Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne']
        have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
        rw [this]; exact hd
      have h9 : 2 ^ (k + 2) ≤ Nat.card S := by
        rw [h7]; exact Nat.pow_le_pow_right two_pos h8
      have h10 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have h11 : 0 < 2 ^ k := by positivity
      omega
  · -- semidihedral
    exfalso
    have h1' : s * s = 1 := by
      have := congrArg (Subtype.val : S → G) h1
      simpa using this
    have h2' : s * r * s⁻¹ = r ^ ((2 : ℤ) ^ (k - 1) - 1) := by
      have := congrArg (Subtype.val : S → G) h2
      simpa using this
    have h4d : (4 : ℤ) ∣ 2 ^ (k - 1) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
    have D : DD S k r s (2 ^ (k - 1) - 1) := ⟨hk3, r'.2, s'.2, hord, hnot, hcov, h1', h2', by
      obtain ⟨m, hm⟩ := h4d
      exact ⟨2 * m - 1, by rw [hm]; ring⟩⟩
    refine D.not_semidihedral H ⟨?_, ⟨1, by ring⟩, ?_⟩
    · obtain ⟨m, hm⟩ := h4d
      exact ⟨m - 1, by rw [hm]; ring⟩
    · rw [hpow]
      intro h
      have h3 : (0 : ℤ) < 2 ^ (k - 1) := by positivity
      have := Int.le_of_dvd (by linarith) h
      linarith

end TwoGrp

end NilpotentMaximal.Internal
