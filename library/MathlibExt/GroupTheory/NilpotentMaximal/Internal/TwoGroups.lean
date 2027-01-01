/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.Normalizers
import MathlibExt.GroupTheory.PGroupNormalSubgroupCenter
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Finite 2-groups without a normal four-group
-/

namespace NilpotentMaximal.Internal

/-! ## Maximal normal abelian subgroups -/

namespace TwoGrp

open Subgroup

variable {P : Type*} [Group P] [Finite P]

/-- A nontrivial normal subgroup of a finite 2-group contains a central involution. -/
public lemma exists_central (hP : IsPGroup 2 P) {N : Subgroup P} [N.Normal]
    (hN : N ≠ ⊥) : ∃ z ∈ N, (∀ g : P, g * z = z * g) ∧ orderOf z = 2 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    rw [h0, pow_zero] at hn
    apply hN
    rw [eq_bot_iff]
    intro x _
    have := (Nat.card_eq_one_iff_unique.mp hn).1
    exact Subgroup.mem_bot.mpr (Subsingleton.elim x 1)
  have h1 := Subgroup.inf_center_ne_bot_of_card_eq_prime_pow Nat.prime_two hn1 hn N hN
  have h2 : IsPGroup 2 (N ⊓ Subgroup.center P : Subgroup P) := hP.to_subgroup _
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp h2
  have hd : 2 ∣ Nat.card (N ⊓ Subgroup.center P : Subgroup P) := by
    rw [hm]
    refine dvd_pow_self 2 fun h ↦ h1 ?_
    rw [h, pow_zero] at hm
    exact Subgroup.eq_bot_of_card_eq _ hm
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hd
  refine ⟨z, z.2.1, fun g ↦ Subgroup.mem_center_iff.mp z.2.2 g, ?_⟩
  rw [Subgroup.orderOf_coe, hz]

/-- There is no normal elementary abelian subgroup of order four. -/
@[expose] public def NoFour (P : Type*) [Group P] : Prop :=
  ∀ E : Subgroup P, E.Normal → Nat.card E = 4 → ¬ ∀ x ∈ E, x * x = 1

/- A normal subgroup of exponent two has order at most two if there is no normal four-group. -/
lemma card_le_two (hP : IsPGroup 2 P) (h4 : NoFour P) {U : Subgroup P} [hU : U.Normal]
    (hexp : ∀ x ∈ U, x * x = 1) : Nat.card U ≤ 2 := by
  by_contra hcon
  have hU1 : U ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.card_bot] at hcon
    omega
  obtain ⟨z, hzU, hzc, hz2⟩ := exists_central hP hU1
  have hZn : (Subgroup.zpowers z).Normal := by
    constructor
    intro x hx g
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h1 : g * z ^ i * g⁻¹ = z ^ i := by
      have : Commute g (z ^ i) := (show Commute g z from hzc g).zpow_right i
      rw [this.eq, mul_inv_cancel_right]
    rw [h1]
    exact Subgroup.zpow_mem_zpowers z i
  set f := QuotientGroup.mk' (Subgroup.zpowers z) with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hker : f.ker = Subgroup.zpowers z := QuotientGroup.ker_mk' _
  have hUq : (U.map f).Normal := hU.map f hsurj
  have hUq1 : U.map f ≠ ⊥ := by
    intro h
    have h1 : U ≤ Subgroup.zpowers z := by
      rw [← hker, ← Subgroup.map_eq_bot_iff]
      exact h
    have h2 := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h1)
    rw [Nat.card_zpowers, hz2] at h2
    exact hcon h2
  obtain ⟨u, huU, huc, hu2⟩ := exists_central (hP.to_quotient _) hUq1
  let E : Subgroup P := (Subgroup.zpowers u).comap f
  have hEU : E ≤ U := by
    intro x hx
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h1 : f x ∈ U.map f := by rw [← hi]; exact Subgroup.zpow_mem _ huU i
    obtain ⟨y, hy, hxy⟩ := h1
    have h2 : y⁻¹ * x ∈ Subgroup.zpowers z := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
    have h3 : x = y * (y⁻¹ * x) := by group
    rw [h3]
    exact U.mul_mem hy ((Subgroup.zpowers_le.mpr hzU) h2)
  have hEn : E.Normal := by
    have h1 : (Subgroup.zpowers u).Normal := by
      constructor
      intro x hx g
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have h1 : g * u ^ i * g⁻¹ = u ^ i := by
        have : Commute g (u ^ i) := (show Commute g u from huc g).zpow_right i
        rw [this.eq, mul_inv_cancel_right]
      rw [h1]
      exact Subgroup.zpow_mem_zpowers u i
    exact h1.comap f
  have hEc : Nat.card E = 4 := by
    change Nat.card ((Subgroup.zpowers u).comap f) = 4
    have h1 : f.ker.relIndex ((Subgroup.zpowers u).comap f) = 2 := by
      rw [Subgroup.relIndex_ker, Subgroup.map_comap_eq_self_of_surjective hsurj, Nat.card_zpowers,
        hu2]
    have h2 := Subgroup.relIndex_mul_card f.ker ((Subgroup.zpowers u).comap f)
    have h3 : f.ker ⊓ (Subgroup.zpowers u).comap f = f.ker :=
      inf_eq_left.mpr (by rw [← MonoidHom.comap_bot]; exact Subgroup.comap_mono bot_le)
    rw [h1, h3, hker, Nat.card_zpowers, hz2] at h2
    exact h2.symm
  exact h4 E hEn hEc fun x hx ↦ hexp x (hEU hx)

/- An abelian normal subgroup is cyclic if there is no normal four-group. -/
lemma isCyclic_of_normal (hP : IsPGroup 2 P) (h4 : NoFour P) {A : Subgroup P} [hA : A.Normal]
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : IsCyclic A := by
  classical
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b ↦ Subtype.ext (hc a a.2 b b.2) }
  -- the elements of order at most two
  let U : Subgroup P :=
    { carrier := {x | x ∈ A ∧ x * x = 1}
      mul_mem' := by
        rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
        refine ⟨A.mul_mem hx hy, ?_⟩
        have := hc y hy x hx
        calc x * y * (x * y) = x * (y * x) * y := by group
          _ = x * (x * y) * y := by rw [this]
          _ = (x * x) * (y * y) := by group
          _ = 1 := by rw [hx1, hy1, one_mul]
      one_mem' := ⟨A.one_mem, one_mul 1⟩
      inv_mem' := by
        rintro x ⟨hx, hx1⟩
        exact ⟨A.inv_mem hx, by rw [← mul_inv_rev, hx1, inv_one]⟩ }
  have hUn : U.Normal := by
    constructor
    rintro x ⟨hx, hx1⟩ g
    refine ⟨hA.conj_mem x hx g, ?_⟩
    have : g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
    rw [this, hx1]; group
  have hU2 : Nat.card U ≤ 2 := card_le_two hP h4 fun x hx ↦ hx.2
  have _ : Fintype A := Fintype.ofFinite A
  -- the number of solutions of `x ^ 2 ^ k = 1`
  have hker : ((Finset.univ : Finset A).filter fun a ↦ a ^ 2 = 1).card ≤ 2 := by
    refine le_trans ?_ hU2
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun a : {a : A // a ^ 2 = 1} ↦
      (⟨a.1, a.1.2, by have := congrArg Subtype.val a.2; simpa [sq] using this⟩ : U)) ?_
    intro a b hab
    have h1 : ((a.1 : A) : P) = b.1 := congrArg (fun x : U ↦ (x : P)) hab
    exact Subtype.ext (Subtype.ext h1)
  have hcount : ∀ k : ℕ, ((Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ k = 1).card ≤ 2 ^ k := by
    intro k
    induction k with
    | zero =>
      have h1 : ((Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ 0 = 1) = {1} := by
        ext a; simp
      rw [h1]; simp
    | succ k ih =>
      have h1 : ((Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ (k + 1) = 1).card ≤
          2 * ((Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ k = 1).card := by
        refine Finset.card_le_mul_card_image_of_maps_to (f := fun a ↦ a ^ 2) ?_ 2 ?_
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨Finset.mem_univ _, by rw [← pow_mul, ← pow_succ', ha.2]⟩
        · intro b hb
          by_cases hne : (((Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ (k + 1) = 1).filter
              fun a ↦ a ^ 2 = b).Nonempty
          · obtain ⟨a₀, ha₀⟩ := hne
            rw [Finset.mem_filter] at ha₀
            refine le_trans (Finset.card_le_card_of_injOn (fun a ↦ a₀⁻¹ * a) ?_ ?_) hker
            · intro a ha
              simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [mul_pow, inv_pow, ha₀.2, ha.2, inv_mul_cancel]
            · intro a _ b _ hab
              exact mul_left_cancel hab
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      calc _ ≤ 2 * ((Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ k = 1).card := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right n (2 ^ m))
  have h1 : ((Finset.univ : Finset A).filter fun a ↦ a ^ n = 1) ⊆
      (Finset.univ : Finset A).filter fun a ↦ a ^ 2 ^ j = 1 := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hj, ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha.2) (hm ▸ _root_.orderOf_dvd_natCard a)
  refine (Finset.card_le_card h1).trans ((hcount j).trans ?_)
  rw [← hj]
  exact Nat.gcd_le_left _ hn

/- There is a normal abelian subgroup that contains its centralizer. -/
lemma exists_self_centralizing (hP : IsPGroup 2 P) : ∃ A : Subgroup P, A.Normal ∧
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ g : P, (∀ a ∈ A, g * a = a * g) → g ∈ A := by
  let S : Set (Subgroup P) := {A | A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}
  have hS : S.Nonempty := ⟨⊥, inferInstance, by
    intro a ha b hb
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]⟩
  obtain ⟨A, ⟨hA, hAc⟩, hmax⟩ := (Set.toFinite S).exists_maximalFor
    (fun A : Subgroup P ↦ Nat.card A) S hS
  refine ⟨A, hA, hAc, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨g₀, hg₀, hg₀A⟩ := hcon
  let C : Subgroup P := Subgroup.centralizer (A : Set P)
  have hCn : C.Normal := Subgroup.normal_centralizer
  have hCmem : ∀ g, g ∈ C ↔ ∀ a ∈ A, a * g = g * a := fun g ↦ by
    rw [Subgroup.mem_centralizer_iff]; rfl
  have hAC : A ≤ C := fun a ha ↦ (hCmem a).mpr fun b hb ↦ hAc b hb a ha
  set f := QuotientGroup.mk' A with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hker : f.ker = A := QuotientGroup.ker_mk' _
  have hCq : (C.map f).Normal := hCn.map f hsurj
  have hCq1 : C.map f ≠ ⊥ := by
    intro h
    apply hg₀A
    rw [← hker, MonoidHom.mem_ker, ← Subgroup.mem_bot, ← h]
    exact ⟨g₀, (hCmem g₀).mpr fun a ha ↦ (hg₀ a ha).symm, rfl⟩
  obtain ⟨u, ⟨x, hxC, hxu⟩, huc, hu2⟩ := exists_central (hP.to_quotient A) hCq1
  let B : Subgroup P := (Subgroup.zpowers u).comap f
  have hAB : A ≤ B := by
    intro a ha
    have h1 : f a = 1 := by rw [← MonoidHom.mem_ker, hker]; exact ha
    change f a ∈ Subgroup.zpowers u
    rw [h1]; exact Subgroup.one_mem _
  have hBel : ∀ b ∈ B, ∃ i : ℤ, ∃ a ∈ A, b = x ^ i * a := by
    intro b hb
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hb
    refine ⟨i, (x ^ i)⁻¹ * b, ?_, by group⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ← hi, hxu, inv_mul_cancel]
  have hBn : B.Normal := by
    have h1 : (Subgroup.zpowers u).Normal := by
      constructor
      intro y hy g
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have h1 : g * u ^ i * g⁻¹ = u ^ i := by
        have : Commute g (u ^ i) := (show Commute g u from huc g).zpow_right i
        rw [this.eq, mul_inv_cancel_right]
      rw [h1]
      exact Subgroup.zpow_mem_zpowers u i
    exact h1.comap f
  have hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
    intro b hb b' hb'
    obtain ⟨i, a, ha, rfl⟩ := hBel b hb
    obtain ⟨j, a', ha', rfl⟩ := hBel b' hb'
    have hx : ∀ a ∈ A, ∀ i : ℤ, Commute a (x ^ i) := fun a ha i ↦
      (show Commute a x from (hCmem x).mp hxC a ha).zpow_right i
    have e1 := (hx a ha j).eq
    have e2 := (hx a' ha' i).eq
    have e3 := hAc a ha a' ha'
    have e4 : x ^ i * x ^ j = x ^ j * x ^ i := by rw [← zpow_add, ← zpow_add, add_comm]
    calc x ^ i * a * (x ^ j * a') = x ^ i * (a * x ^ j) * a' := by group
      _ = x ^ i * x ^ j * (a * a') := by rw [e1]; group
      _ = x ^ j * x ^ i * (a' * a) := by rw [e4, e3]
      _ = x ^ j * (x ^ i * a') * a := by group
      _ = x ^ j * (a' * x ^ i) * a := by rw [e2]
      _ = _ := by group
  have h1 := hmax (show B ∈ S from ⟨hBn, hBc⟩)
      (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hAB))
  have h2 : A = B := Subgroup.eq_of_le_of_card_ge hAB h1
  have h3 : u = 1 := by
    have h4 : x ∈ B := by
      change f x ∈ Subgroup.zpowers u
      rw [hxu]; exact Subgroup.mem_zpowers u
    rw [← h2, ← hker, MonoidHom.mem_ker, hxu] at h4
    exact h4
  rw [h3, orderOf_one] at hu2
  omega

end TwoGrp

/-! ## The cyclic subgroup and its involutory automorphisms -/

namespace TwoGrp

open Subgroup

/- Square roots of one modulo a power of two. -/
lemma sq_arith {n : ℕ} (hn : 3 ≤ n) {c : ℤ} (hc : Odd c) (h : (2 ^ n : ℤ) ∣ c * c - 1) :
    (2 ^ (n - 1) : ℤ) ∣ c - 1 ∨ (2 ^ (n - 1) : ℤ) ∣ c + 1 := by
  obtain ⟨m, rfl⟩ := hc
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h1 : (2 ^ j : ℤ) ∣ m * (m + 1) := by
    have h2 : (2 * m + 1) * (2 * m + 1) - 1 = 4 * (m * (m + 1)) := by ring
    rw [h2, show (2 ^ (j + 2) : ℤ) = 4 * 2 ^ j by ring] at h
    exact Int.dvd_of_mul_dvd_mul_left (by norm_num) h
  have hcop : ∀ x : ℤ, Odd x → IsCoprime (2 ^ j : ℤ) x := by
    intro x hx
    apply IsCoprime.pow_left
    obtain ⟨t, rfl⟩ := hx
    exact ⟨-t, 1, by ring⟩
  have e : j + 2 - 1 = j + 1 := by omega
  rw [e]
  rcases Int.even_or_odd m with hm | hm
  · left
    have h2 : (2 ^ j : ℤ) ∣ m := (hcop (m + 1) hm.add_one).dvd_of_dvd_mul_right h1
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by rw [ht]; ring⟩
  · right
    have h2 : (2 ^ j : ℤ) ∣ m + 1 := (hcop m hm).dvd_of_dvd_mul_left h1
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by linear_combination 2 * ht⟩

variable {P : Type*} [Group P] [Finite P]

/- The data of a cyclic normal self-centralizing subgroup. -/
structure Cyc (P : Type*) [Group P] (a : P) (n : ℕ) (c : P → ℤ) : Prop where
  ord : orderOf a = 2 ^ n
  conj : ∀ x, x * a * x⁻¹ = a ^ c x
  self : ∀ x, x * a = a * x → x ∈ Subgroup.zpowers a

variable {a : P} {n : ℕ} {c : P → ℤ}

omit [Finite P] in
lemma Cyc.zpow_eq (C : Cyc P a n c) {i j : ℤ} : a ^ i = a ^ j ↔ (2 ^ n : ℤ) ∣ i - j := by
  have := orderOf_dvd_sub_iff_zpow_eq_zpow (x := a) (a := i) (b := j)
  rw [C.ord] at this
  rw [← this]
  push_cast
  rfl

omit [Finite P] in
lemma Cyc.zpow_one (C : Cyc P a n c) {i : ℤ} : a ^ i = 1 ↔ (2 ^ n : ℤ) ∣ i := by
  have := C.zpow_eq (i := i) (j := 0)
  rwa [zpow_zero, sub_zero] at this

omit [Finite P] in
lemma Cyc.conj_zpow (C : Cyc P a n c) (x : P) (i : ℤ) : x * a ^ i * x⁻¹ = a ^ (c x * i) := by
  rw [← _root_.conj_zpow, C.conj, ← zpow_mul]

omit [Finite P] in
lemma Cyc.mul (C : Cyc P a n c) (x y : P) : (2 ^ n : ℤ) ∣ c (x * y) - c x * c y := by
  rw [← C.zpow_eq, ← C.conj]
  have h1 : x * y * a * (x * y)⁻¹ = x * (y * a * y⁻¹) * x⁻¹ := by group
  rw [h1, C.conj y, C.conj_zpow]

omit [Finite P] in
lemma Cyc.mem_iff (C : Cyc P a n c) (x : P) : x ∈ Subgroup.zpowers a ↔ (2 ^ n : ℤ) ∣ c x - 1 := by
  rw [← C.zpow_eq, ← C.conj, _root_.zpow_one]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    have : a ^ i * a = a * a ^ i := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
    rw [this, mul_inv_cancel_right]
  · intro h
    exact C.self x (mul_inv_eq_iff_eq_mul.mp h)

omit [Finite P] in
lemma Cyc.odd (C : Cyc P a n c) (hn : 1 ≤ n) (x : P) : Odd (c x) := by
  have h1 := C.mul x x⁻¹
  have h2 : (2 ^ n : ℤ) ∣ c (x * x⁻¹) - 1 := by
    rw [← C.mem_iff, mul_inv_cancel]; exact Subgroup.one_mem _
  have h3 : (2 : ℤ) ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h4 := h3.trans h1
  have h5 := h3.trans h2
  by_contra hcon
  rw [Int.not_odd_iff_even] at hcon
  have h6 : (2 : ℤ) ∣ c x * c x⁻¹ := Dvd.dvd.mul_right hcon.two_dvd _
  omega

lemma coprime_two_pow {n : ℕ} {x : ℤ} (hx : Odd x) : IsCoprime (2 ^ n : ℤ) x := by
  apply IsCoprime.pow_left
  obtain ⟨t, rfl⟩ := hx
  exact ⟨-t, 1, by ring⟩

omit [Finite P] in
lemma Cyc.comm_mem (C : Cyc P a n c) (hn : 1 ≤ n) (x y : P) :
    x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers a := by
  rw [C.mem_iff]
  set w := x * y * x⁻¹ * y⁻¹ with hw
  have h1 := C.mul w (y * x)
  have h2 : w * (y * x) = x * y := by rw [hw]; group
  rw [h2] at h1
  have h3 := C.mul x y
  have h4 := C.mul y x
  have h5 : (2 ^ n : ℤ) ∣ (c w - 1) * c (y * x) := by
    have : (c w - 1) * c (y * x) = (c (x * y) - c x * c y) - (c (x * y) - c w * c (y * x)) -
        (c (y * x) - c y * c x) := by ring
    rw [this]
    exact dvd_sub (dvd_sub h3 h1) h4
  exact (coprime_two_pow (C.odd hn _)).dvd_of_dvd_mul_right h5

/- An element outside the cyclic group with square inside acts as `-1` modulo `4`, and as `-1`
modulo `2 ^ (n - 1)`. -/
lemma Cyc.key (C : Cyc P a n c) (hP : IsPGroup 2 P) (h4 : NoFour P) (hn : 2 ≤ n) {x : P}
    (hx : x ∉ Subgroup.zpowers a) (hx2 : x * x ∈ Subgroup.zpowers a) :
    (2 ^ (n - 1) : ℤ) ∣ c x + 1 ∧ (4 : ℤ) ∣ c x + 1 := by
  have hodd := C.odd (by omega) x
  have hsq : (2 ^ n : ℤ) ∣ c x * c x - 1 := by
    have h1 := C.mul x x
    have h2 := (C.mem_iff _).mp hx2
    have : c x * c x - 1 = (c (x * x) - 1) - (c (x * x) - c x * c x) := by ring
    rw [this]
    exact dvd_sub h2 h1
  have hne : ¬ (2 ^ n : ℤ) ∣ c x - 1 := fun h ↦ hx ((C.mem_iff x).mpr h)
  by_cases hn2 : n = 2
  · subst hn2
    obtain ⟨m, hm⟩ := hodd
    have h1 : (4 : ℤ) ∣ c x + 1 := by
      have : ¬ (4 : ℤ) ∣ c x - 1 := by simpa using hne
      omega
    exact ⟨by norm_num; omega, h1⟩
  have hn3 : 3 ≤ n := by omega
  have h4n : (4 : ℤ) ∣ 2 ^ (n - 1) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact pow_dvd_pow 2 (by omega)
  rcases sq_arith hn3 hodd hsq with h1 | h1
  swap
  · exact ⟨h1, h4n.trans h1⟩
  exfalso
  -- `c x = 1 + 2 ^ (n - 1) t` with `t` odd: there is a normal four-group
  obtain ⟨t, ht⟩ := h1
  have hpow : (2 ^ n : ℤ) = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have htodd : Odd t := by
    by_contra hcon
    rw [Int.not_odd_iff_even] at hcon
    obtain ⟨s, hs⟩ := hcon
    exact hne ⟨s, by rw [ht, hs, hpow]; ring⟩
  obtain ⟨d, hd⟩ := Subgroup.mem_zpowers_iff.mp hx2
  -- `d` is even
  have hdc : (2 ^ n : ℤ) ∣ d * (c x - 1) := by
    have h1 : x * a ^ d * x⁻¹ = a ^ d := by rw [hd]; group
    rw [C.conj_zpow, C.zpow_eq] at h1
    have : d * (c x - 1) = c x * d - d := by ring
    rw [this]; exact h1
  have hdeven : Even d := by
    rw [ht, hpow] at hdc
    have h1 : (2 : ℤ) ∣ d * t := by
      have h2 : (2 ^ (n - 1) : ℤ) * 2 ∣ 2 ^ (n - 1) * (d * t) := by
        have : (2 ^ (n - 1) : ℤ) * (d * t) = d * (2 ^ (n - 1) * t) := by ring
        rw [this, mul_comm (2 ^ (n - 1) : ℤ) 2]; exact hdc
      exact Int.dvd_of_mul_dvd_mul_left (by positivity) h2
    have h2 : IsCoprime (2 : ℤ) t := by
      have := coprime_two_pow (n := 1) htodd
      simpa using this
    exact even_iff_two_dvd.mpr (h2.dvd_of_dvd_mul_right h1)
  obtain ⟨e, he⟩ := hdeven
  -- `c x + 1 = 2 u` with `u` odd
  obtain ⟨u, hu, huodd⟩ : ∃ u, c x + 1 = 2 * u ∧ Odd u := by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 2 := ⟨n - 3, by omega⟩
    refine ⟨1 + 2 * (2 ^ m * t), ?_, ⟨2 ^ m * t, by ring⟩⟩
    rw [hm] at ht
    linear_combination ht
  obtain ⟨v, w, hvw⟩ : IsCoprime (2 ^ n : ℤ) u := coprime_two_pow huodd
  -- the involution
  have hinvc : ∀ i : ℤ, x * a ^ i * (x * a ^ i) = a ^ (d + i * (c x + 1)) := by
    intro i
    have h1 : x * a ^ i * (x * a ^ i) = (x * a ^ i * x⁻¹) * (x * x) * a ^ i := by group
    rw [h1, C.conj_zpow, ← hd, ← zpow_add, ← zpow_add]
    congr 1; ring
  set x' := x * a ^ (-e * w) with hx'
  have hx'2 : x' * x' = 1 := by
    rw [hx', hinvc, C.zpow_one, he, hu]
    exact ⟨2 * e * v, by linear_combination -2 * e * hvw⟩
  have hx'A : x' ∉ Subgroup.zpowers a := by
    intro h
    apply hx
    have h1 : x = x' * a ^ (e * w) := by rw [hx', mul_assoc, ← zpow_add]; ring_nf; simp
    rw [h1]
    exact Subgroup.mul_mem _ h (Subgroup.zpow_mem_zpowers a _)
  -- the central involution
  set z := a ^ (2 ^ (n - 1) : ℤ) with hz
  have hz2 : z * z = 1 := by
    rw [hz, ← zpow_add, C.zpow_one, hpow]; exact ⟨1, by ring⟩
  have hzne : z ≠ 1 := by
    rw [hz, Ne, C.zpow_one, hpow]
    intro h
    have h1 := Int.le_of_dvd (by positivity) h
    have h2 : (0 : ℤ) < 2 ^ (n - 1) := by positivity
    omega
  have hzc : ∀ g : P, g * z * g⁻¹ = z := by
    intro g
    rw [hz, C.conj_zpow, C.zpow_eq]
    obtain ⟨m, hm⟩ := C.odd (by omega) g
    exact ⟨m, by rw [hm, hpow]; ring⟩
  have hzc' : ∀ g : P, g * z = z * g := fun g ↦ mul_inv_eq_iff_eq_mul.mp (hzc g)
  -- conjugates of the involution
  have hconj : ∀ g : P, g * x' * g⁻¹ = x' ∨ g * x' * g⁻¹ = x' * z := by
    intro g
    have h1 : x'⁻¹ * (g * x' * g⁻¹) ∈ Subgroup.zpowers a := by
      have := C.comm_mem (by omega) x'⁻¹ g
      have e1 : x'⁻¹ * (g * x' * g⁻¹) = x'⁻¹ * g * x'⁻¹⁻¹ * g⁻¹ := by group
      rw [e1]; exact this
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h1
    have h2 : g * x' * g⁻¹ = x' * a ^ i := by rw [hi]; group
    have h3 : (x' * a ^ i) * (x' * a ^ i) = 1 := by
      rw [← h2]
      calc g * x' * g⁻¹ * (g * x' * g⁻¹) = g * (x' * x') * g⁻¹ := by group
        _ = 1 := by rw [hx'2]; group
    have h4 : x' * a ^ i = x * a ^ (-e * w + i) := by rw [hx', mul_assoc, ← zpow_add]
    rw [h4, hinvc, C.zpow_one] at h3
    have h5 : (2 ^ n : ℤ) ∣ i * (c x + 1) := by
      have h6 : (2 ^ n : ℤ) ∣ d + (-e * w) * (c x + 1) := by
        rw [← C.zpow_one, ← hinvc, ← hx', hx'2]
      have : i * (c x + 1) = (d + (-e * w + i) * (c x + 1)) - (d + (-e * w) * (c x + 1)) := by ring
      rw [this]; exact dvd_sub h3 h6
    rw [hu, hpow] at h5
    have h6 : (2 ^ (n - 1) : ℤ) ∣ i := by
      have h7 : (2 : ℤ) * 2 ^ (n - 1) ∣ 2 * (i * u) := by
        have : (2 : ℤ) * (i * u) = i * (2 * u) := by ring
        rw [this]; exact h5
      exact (coprime_two_pow huodd).dvd_of_dvd_mul_right
        (Int.dvd_of_mul_dvd_mul_left (by norm_num) h7)
    obtain ⟨j, hj⟩ := h6
    rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [h2, C.zpow_one.mpr ⟨m, by rw [hj, hm, hpow]; ring⟩, mul_one]
    · right
      rw [h2, hz]
      congr 1
      rw [C.zpow_eq]
      exact ⟨m, by rw [hj, hm, hpow]; ring⟩
  -- the normal subgroup of exponent two
  let U : Subgroup P :=
    { carrier := {g | g = 1 ∨ g = z ∨ g = x' ∨ g = x' * z}
      mul_mem' := by
        have e1 := hzc' x'
        have e2 : z * x' = x' * z := e1.symm
        have e3 : z * (x' * z) = x' := by rw [← mul_assoc, e2, mul_assoc, hz2, mul_one]
        have e4 : x' * z * x' = z := by rw [mul_assoc, e2, ← mul_assoc, hx'2, one_mul]
        have e5 : x' * z * (x' * z) = 1 := by rw [← mul_assoc, e4, hz2]
        have e6 : x' * (x' * z) = z := by rw [← mul_assoc, hx'2, one_mul]
        have e7 : x' * z * z = x' := by rw [mul_assoc, hz2, mul_one]
        rintro g g' (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, one_mul, mul_one, hz2, hx'2, e2, e3, e4, e5, e6, e7,
            true_or,
            or_true]
      one_mem' := Or.inl rfl
      inv_mem' := by
        have e1 : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz2
        have e2 : x'⁻¹ = x' := inv_eq_of_mul_eq_one_left hx'2
        rintro g (rfl | rfl | rfl | rfl)
        · left; exact inv_one
        · right; left; exact e1
        · right; right; left; exact e2
        · right; right; right; rw [mul_inv_rev, e1, e2]; exact (hzc' x').symm }
  have hUn : U.Normal := by
    constructor
    have h1 : ∀ g : P, g * (x' * z) * g⁻¹ = g * x' * g⁻¹ * z := by
      intro g
      calc g * (x' * z) * g⁻¹ = g * x' * g⁻¹ * (g * z * g⁻¹) := by group
        _ = _ := by rw [hzc g]
    rintro y (rfl | rfl | rfl | rfl) g
    · left; group
    · right; left; exact hzc g
    · rcases hconj g with h | h
      · right; right; left; exact h
      · right; right; right; exact h
    · rcases hconj g with h | h
      · right; right; right; rw [h1, h]
      · right; right; left; rw [h1, h, mul_assoc, hz2, mul_one]
  have hU2 : Nat.card U ≤ 2 := by
    refine card_le_two hP h4 ?_
    have e1 := hzc' x'
    rintro y (rfl | rfl | rfl | rfl)
    · exact one_mul 1
    · exact hz2
    · exact hx'2
    · calc x' * z * (x' * z) = x' * (z * x') * z := by group
        _ = x' * (x' * z) * z := by rw [e1]
        _ = (x' * x') * (z * z) := by group
        _ = 1 := by rw [hx'2, hz2, one_mul]
  have h1U : (1 : P) ∈ U := U.one_mem
  have hzU : z ∈ U := Or.inr (Or.inl rfl)
  have hxU : x' ∈ U := Or.inr (Or.inr (Or.inl rfl))
  have hx'1 : x' ≠ 1 := fun h ↦ hx'A (by rw [h]; exact Subgroup.one_mem _)
  have hx'z : x' ≠ z := fun h ↦ hx'A (by rw [h, hz]; exact Subgroup.zpow_mem_zpowers a _)
  classical
  have _ : Fintype U := Fintype.ofFinite U
  have h3 : ({⟨1, h1U⟩, ⟨z, hzU⟩, ⟨x', hxU⟩} : Finset U).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h; exact hzne (congrArg Subtype.val h).symm
    · intro h; exact hx'1 (congrArg Subtype.val h).symm
    · intro h; exact hx'z (congrArg Subtype.val h).symm
  have h5 := Finset.card_le_univ ({⟨1, h1U⟩, ⟨z, hzU⟩, ⟨x', hxU⟩} : Finset U)
  rw [h3, ← Nat.card_eq_fintype_card] at h5
  omega

end TwoGrp

/-! ## The cyclic, quaternion, dihedral and semidihedral cases -/

namespace TwoGrp

open Subgroup

variable {P : Type*} [Group P] [Finite P]

/- **`2`-groups without a normal four-group** are cyclic, generalized quaternion, dihedral of order
at least `16`, or semidihedral. -/
/-- A finite 2-group without a normal four-group is cyclic or has the displayed index-two
presentation of generalized quaternion, dihedral or semidihedral type. -/
public theorem classify (hP : IsPGroup 2 P) (h4 : NoFour P) : IsCyclic P ∨
    ∃ (k : ℕ) (r s : P), 2 ≤ k ∧ orderOf r = 2 ^ k ∧ s ∉ Subgroup.zpowers r ∧
      (∀ g, g ∈ Subgroup.zpowers r ∨ s * g ∈ Subgroup.zpowers r) ∧
      ((s * s = r ^ 2 ^ (k - 1) ∧ s * r * s⁻¹ = r⁻¹) ∨
        (3 ≤ k ∧ s * s = 1 ∧ s * r * s⁻¹ = r⁻¹) ∨
        (3 ≤ k ∧ s * s = 1 ∧ s * r * s⁻¹ = r ^ ((2 : ℤ) ^ (k - 1) - 1))) := by
  obtain ⟨A, hAn, hAc, hAs⟩ := exists_self_centralizing hP
  obtain ⟨⟨a, haA⟩, ha⟩ := (isCyclic_of_normal hP h4 hAc).exists_generator
  have hAa : A = Subgroup.zpowers a := by
    apply le_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (ha ⟨x, hx⟩)
      exact Subgroup.mem_zpowers_iff.mpr ⟨i, congrArg Subtype.val hi⟩
    · exact Subgroup.zpowers_le.mpr haA
  obtain ⟨n, hn⟩ : ∃ n, orderOf a = 2 ^ n := by
    obtain ⟨m, hm⟩ := hP a
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hm)
    exact ⟨j, hj⟩
  have hc : ∀ x : P, ∃ i : ℤ, x * a * x⁻¹ = a ^ i := by
    intro x
    have h1 := hAn.conj_mem a haA x
    rw [hAa] at h1
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp h1
    exact ⟨i, hi.symm⟩
  choose c hc using hc
  have C : Cyc P a n c := ⟨hn, hc, fun x hx ↦ by
    rw [← hAa]
    refine hAs x fun b hb ↦ ?_
    rw [hAa] at hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ((show Commute x a from hx).zpow_right i).eq⟩
  by_cases hall : ∀ x : P, x ∈ Subgroup.zpowers a
  · left; exact ⟨a, hall⟩
  right
  push Not at hall
  obtain ⟨y₀, hy₀⟩ := hall
  -- the cyclic group has order at least four
  have hn2 : 2 ≤ n := by
    by_contra hcon
    apply hy₀
    rw [C.mem_iff]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : n = 1 := by omega
      obtain ⟨m, hm⟩ := C.odd (by omega) y₀
      subst hn1
      exact ⟨m, by rw [hm]; ring⟩
  -- every square lies in the cyclic group
  have hsq : ∀ y : P, y * y ∈ Subgroup.zpowers a := by
    intro y
    by_contra hcon
    -- The least positive power of `y` in the cyclic group
    have hex : ∃ j : ℕ, y ^ 2 ^ j ∈ Subgroup.zpowers a := by
      obtain ⟨m, hm⟩ := hP y
      exact ⟨m, by rw [hm]; exact Subgroup.one_mem _⟩
    classical
    set j := Nat.find hex with hj
    have hj1 := Nat.find_spec hex
    have hj2 : 2 ≤ j := by
      by_contra h
      have h1 : j = 0 ∨ j = 1 := by omega
      rcases h1 with h1 | h1
      · rw [← hj, h1, pow_zero, pow_one] at hj1
        exact hcon (Subgroup.mul_mem _ hj1 hj1)
      · rw [← hj, h1, pow_one, sq] at hj1
        exact hcon hj1
    obtain ⟨i, hi⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have hw1 : y ^ 2 ^ (i + 1) ∉ Subgroup.zpowers a := Nat.find_min hex (by omega)
    have hw2 : y ^ 2 ^ (i + 1) * y ^ 2 ^ (i + 1) ∈ Subgroup.zpowers a := by
      rw [← pow_add, ← two_mul, ← pow_succ', show i + 1 + 1 = i + 2 by omega, ← hi]
      exact hj1
    have h1 := (C.key hP h4 hn2 hw1 hw2).2
    have h2 := C.mul (y ^ 2 ^ i) (y ^ 2 ^ i)
    rw [← pow_add, ← two_mul, ← pow_succ'] at h2
    have h3 : (4 : ℤ) ∣ 2 ^ n := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hn2
    have h4 := h3.trans h2
    obtain ⟨m, hm⟩ := C.odd (by omega) (y ^ 2 ^ i)
    rw [hm] at h4
    have h5 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
    rw [h5] at h4
    omega
  -- there is only one nontrivial coset
  have hcos : ∀ x y : P, x ∉ Subgroup.zpowers a → y ∉ Subgroup.zpowers a →
      x * y ∈ Subgroup.zpowers a := by
    intro x y hx hy
    by_contra hcon
    have h1 := (C.key hP h4 hn2 hx (hsq x)).2
    have h2 := (C.key hP h4 hn2 hy (hsq y)).2
    have h3 := (C.key hP h4 hn2 hcon (hsq (x * y))).2
    have h4 : (4 : ℤ) ∣ 2 ^ n := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hn2
    have h5 := h4.trans (C.mul x y)
    obtain ⟨α, hα⟩ := h1
    obtain ⟨β, hβ⟩ := h2
    have h6 : c x * c y = 4 * (4 * α * β - α - β) + 1 := by
      have e1 : c x = 4 * α - 1 := by linarith
      have e2 : c y = 4 * β - 1 := by linarith
      rw [e1, e2]; ring
    rw [h6] at h5
    omega
  have hcov : ∀ x : P, x ∉ Subgroup.zpowers a → ∀ g : P, g ∈ Subgroup.zpowers a ∨
      x * g ∈ Subgroup.zpowers a := by
    intro x hx g
    by_cases hg : g ∈ Subgroup.zpowers a
    · exact Or.inl hg
    · exact Or.inr (hcos x g hx hg)
  have hpow : (2 ^ n : ℤ) = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  set x := y₀ with hxdef
  obtain ⟨d, hd⟩ := Subgroup.mem_zpowers_iff.mp (hsq x)
  have hdc : (2 ^ n : ℤ) ∣ d * (c x - 1) := by
    have h1 : x * a ^ d * x⁻¹ = a ^ d := by rw [hd]; group
    rw [C.conj_zpow, C.zpow_eq] at h1
    have : d * (c x - 1) = c x * d - d := by ring
    rw [this]; exact h1
  obtain ⟨hk1, hk2⟩ := C.key hP h4 hn2 hy₀ (hsq x)
  obtain ⟨t, ht⟩ := hk1
  -- `c x - 1` is twice an odd number
  obtain ⟨u, hu, huo⟩ : ∃ u, c x - 1 = 2 * u ∧ Odd u := by
    obtain ⟨m, hm⟩ := hk2
    exact ⟨2 * m - 1, by linarith, ⟨m - 1, by ring⟩⟩
  have hd2 : (2 ^ (n - 1) : ℤ) ∣ d := by
    rw [hu, hpow] at hdc
    have h7 : (2 : ℤ) * 2 ^ (n - 1) ∣ 2 * (d * u) := by
      have : (2 : ℤ) * (d * u) = d * (2 * u) := by ring
      rw [this]; exact hdc
    exact (coprime_two_pow huo).dvd_of_dvd_mul_right (Int.dvd_of_mul_dvd_mul_left (by norm_num) h7)
  have hzc : (a ^ 2 ^ (n - 1) : P) = a ^ ((2 : ℤ) ^ (n - 1)) := by
    rw [← zpow_natCast]; congr 1
  have hx2 : x * x = 1 ∨ x * x = a ^ 2 ^ (n - 1) := by
    obtain ⟨j, hj⟩ := hd2
    rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [← hd, C.zpow_one]
      exact ⟨m, by rw [hj, hm, hpow]; ring⟩
    · right
      rw [← hd, hzc, C.zpow_eq]
      exact ⟨m, by rw [hj, hm, hpow]; ring⟩
  rcases Int.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `x` inverts `a`
    have hinv : x * a * x⁻¹ = a⁻¹ := by
      rw [hc, ← zpow_neg_one, C.zpow_eq]
      exact ⟨m, by linear_combination ht + 2 ^ (n - 1) * hm - m * hpow⟩
    rcases hx2 with h1 | h1
    · by_cases hn3 : 3 ≤ n
      · exact ⟨n, a, x, hn2, hn, hy₀, hcov x hy₀, Or.inr (Or.inl ⟨hn3, h1, hinv⟩)⟩
      · -- the dihedral group of order eight has a normal four-group
        exfalso
        have hn2' : n = 2 := by omega
        subst hn2'
        have hinvz : ∀ i : ℤ, x * a ^ i * x⁻¹ = a ^ (-i) := by
          intro i
          rw [← _root_.conj_zpow, hinv, inv_zpow, zpow_neg]
        have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_left h1
        have ha4 : ∀ i : ℤ, a ^ (2 * i) = 1 ∨ a ^ (2 * i) = a ^ (2 : ℤ) := by
          intro i
          rcases Int.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
          · left; rw [C.zpow_one]; exact ⟨m, by rw [hm]; ring⟩
          · right; rw [C.zpow_eq]; exact ⟨m, by rw [hm]; ring⟩
        -- the subgroup `{a ^ (2 i), x a ^ (2 i)}`
        let U : Subgroup P :=
          { carrier := {g | ∃ i : ℤ, g = a ^ (2 * i) ∨ g = x * a ^ (2 * i)}
            mul_mem' := by
              rintro g g' ⟨i, hi⟩ ⟨j, hj⟩
              have e : ∀ i : ℤ, a ^ i * x = x * a ^ (-i) := by
                intro i
                have := hinvz (-i)
                rw [neg_neg] at this
                rw [← this]; group
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · exact ⟨i + j, Or.inl (by rw [← zpow_add]; ring_nf)⟩
              · refine ⟨-i + j, Or.inr ?_⟩
                rw [← mul_assoc, e, mul_assoc, ← zpow_add]; ring_nf
              · exact ⟨i + j, Or.inr (by rw [mul_assoc, ← zpow_add]; ring_nf)⟩
              · refine ⟨-i + j, Or.inl ?_⟩
                have : x * a ^ (2 * i) * (x * a ^ (2 * j)) =
                    x * (a ^ (2 * i) * x) * a ^ (2 * j) := by
                  group
                rw [this, e, ← mul_assoc x x, h1, one_mul, ← zpow_add]; ring_nf
            one_mem' := ⟨0, Or.inl (by simp)⟩
            inv_mem' := by
              have e : ∀ i : ℤ, a ^ i * x = x * a ^ (-i) := by
                intro i
                have := hinvz (-i)
                rw [neg_neg] at this
                rw [← this]; group
              rintro g ⟨i, rfl | rfl⟩
              · exact ⟨-i, Or.inl (by rw [← zpow_neg]; ring_nf)⟩
              · refine ⟨i, Or.inr ?_⟩
                rw [mul_inv_rev, ← zpow_neg, hxinv, e, neg_neg] }
        have hUn : U.Normal := by
          constructor
          rintro y ⟨i, hi⟩ g
          have key : ∀ j : ℤ, a ^ j * x * a ^ (-j) = x * a ^ (2 * (-j)) := by
            intro j
            have := hinvz (-j)
            rw [neg_neg] at this
            have e : a ^ j * x = x * a ^ (-j) := by rw [← this]; group
            rw [e, mul_assoc, ← zpow_add]; ring_nf
          rcases hcov x hy₀ g with hg | hg
          · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
            rcases hi with rfl | rfl
            · exact ⟨i, Or.inl (by rw [← zpow_neg, ← zpow_add, ← zpow_add]; ring_nf)⟩
            · refine ⟨-j + i, Or.inr ?_⟩
              calc a ^ j * (x * a ^ (2 * i)) * (a ^ j)⁻¹ =
                    (a ^ j * x * a ^ (-j)) * a ^ (2 * i) := by
                    have : a ^ (2 * i) * (a ^ j)⁻¹ = a ^ (-j) * a ^ (2 * i) := by
                      rw [← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
                    rw [mul_assoc, mul_assoc x, this]; group
                _ = _ := by rw [key, mul_assoc, ← zpow_add]; ring_nf
          · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hg
            have hgj : g = x * a ^ j := by rw [hj, ← mul_assoc, h1, one_mul]
            rcases hi with rfl | rfl
            · refine ⟨-i, Or.inl ?_⟩
              rw [hgj]
              calc x * a ^ j * a ^ (2 * i) * (x * a ^ j)⁻¹ =
                    x * (a ^ j * a ^ (2 * i) * a ^ (-j)) * x⁻¹ := by group
                _ = _ := by rw [← zpow_add, ← zpow_add, hinvz]; ring_nf
            · refine ⟨j - i, Or.inr ?_⟩
              rw [hgj]
              have e2 : a ^ (2 * i) * a ^ (-j) = a ^ (-j) * a ^ (2 * i) := by
                rw [← zpow_add, ← zpow_add, add_comm]
              calc x * a ^ j * (x * a ^ (2 * i)) * (x * a ^ j)⁻¹ =
                    x * (a ^ j * x * (a ^ (2 * i) * a ^ (-j))) * x⁻¹ := by group
                _ = x * ((a ^ j * x * a ^ (-j)) * a ^ (2 * i)) * x⁻¹ := by rw [e2]; group
                _ = x * (x * a ^ (2 * (-j) + 2 * i)) * x⁻¹ := by
                    rw [key, mul_assoc x (a ^ (2 * -j)) (a ^ (2 * i)), ← zpow_add]
                _ = x * (x * a ^ (2 * (-j) + 2 * i) * x⁻¹) := by group
                _ = _ := by rw [hinvz]; ring_nf
        have hU2 : Nat.card U ≤ 2 := by
          refine card_le_two hP h4 ?_
          rintro y ⟨i, rfl | rfl⟩
          · rw [← zpow_add, C.zpow_one]; exact ⟨i, by ring⟩
          · calc x * a ^ (2 * i) * (x * a ^ (2 * i)) =
                  (x * a ^ (2 * i) * x⁻¹) * (x * x) * a ^ (2 * i) := by group
              _ = 1 := by rw [hinvz, h1, mul_one, ← zpow_add, neg_add_cancel, zpow_zero]
        have h1U : (1 : P) ∈ U := U.one_mem
        have hzU : a ^ (2 : ℤ) ∈ U := ⟨1, Or.inl (by norm_num)⟩
        have hxU : x ∈ U := ⟨0, Or.inr (by simp)⟩
        have hz1 : a ^ (2 : ℤ) ≠ 1 := by
          rw [Ne, C.zpow_one]; norm_num
        have hx1 : x ≠ 1 := fun h ↦ hy₀ (by rw [h]; exact Subgroup.one_mem _)
        have hxz : x ≠ a ^ (2 : ℤ) := fun h ↦ hy₀ (by rw [h]; exact Subgroup.zpow_mem_zpowers a _)
        classical
        have _ : Fintype U := Fintype.ofFinite U
        have h3 : ({⟨1, h1U⟩, ⟨a ^ (2 : ℤ), hzU⟩, ⟨x, hxU⟩} : Finset U).card = 3 := by
          rw [Finset.card_eq_three]
          refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
          · intro h; exact hz1 (congrArg Subtype.val h).symm
          · intro h; exact hx1 (congrArg Subtype.val h).symm
          · intro h; exact hxz (congrArg Subtype.val h).symm
        have h5 := Finset.card_le_univ ({⟨1, h1U⟩, ⟨a ^ (2 : ℤ), hzU⟩, ⟨x, hxU⟩} : Finset U)
        rw [h3, ← Nat.card_eq_fintype_card] at h5
        omega
    · exact ⟨n, a, x, hn2, hn, hy₀, hcov x hy₀, Or.inl ⟨h1, hinv⟩⟩
  · -- the semidihedral case
    have hn3 : 3 ≤ n := by
      by_contra hcon
      have hn2' : n = 2 := by omega
      subst hn2'
      norm_num at ht
      omega
    have hsd : ∀ y : P, y * a * y⁻¹ = x * a * x⁻¹ → y * a * y⁻¹ = a ^ ((2 : ℤ) ^ (n - 1) - 1) := by
      intro y hy
      rw [hy, hc, C.zpow_eq]
      exact ⟨m, by linear_combination ht + 2 ^ (n - 1) * hm - m * hpow⟩
    rcases hx2 with h1 | h1
    · exact ⟨n, a, x, hn2, hn, hy₀, hcov x hy₀, Or.inr (Or.inr ⟨hn3, h1, hsd x rfl⟩)⟩
    · -- replace `x` by `x a`
      have hxa : x * a ∉ Subgroup.zpowers a := fun h ↦
        hy₀ ((Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers a)).mp h)
      refine ⟨n, a, x * a, hn2, hn, hxa, hcov _ hxa, Or.inr (Or.inr ⟨hn3, ?_, hsd _ (by group)⟩)⟩
      have h2 : x * a * (x * a) = (x * a * x⁻¹) * (x * x) * a := by group
      rw [h2, hc, h1, hzc, ← zpow_add, ← zpow_add_one, C.zpow_one]
      exact ⟨m + 1, by linear_combination ht + 2 ^ (n - 1) * hm - (m + 1) * hpow⟩

end TwoGrp

end NilpotentMaximal.Internal
