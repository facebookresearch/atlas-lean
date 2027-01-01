/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30
public import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.BlockCore

/-!
# Coprime actions modulo the product of the block cores

Under the hypotheses of `difference_mem_of_sigmaSubnormal`, the conjugation difference
descends the σ-subnormal chain without requiring the subgroup containing the difference to
be normal. In `commute_of_kills_block_cores`, we track a point whose image is moved rather
than assuming the minimal subgroup has nontrivial image.
-/

open Subgroup
open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

namespace MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal

variable {G H I : Type} [Group G] [Group H] {σ : I → Set ℕ} {i : I}

private theorem eq_one_of_coprime_order {n : ℕ} {x : G} (hx : x ^ n = 1)
    (hc : n.Coprime (Nat.card G)) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_natCard x))

private theorem descend_step (hσ : IsPrimePartition σ) {K : Subgroup G}
    (hs : K.Normal ∨ IsSigmaPrimary σ K.normalCore.index)
    {m n : ℕ} (hm : IsPiNumber (σ i)ᶜ m) (hn : IsPiNumber (σ i) n)
    {w y : G} (hy : y ∈ K) (hy' : y ^ n = 1) (hw : w ^ m = 1) (hwy : (w * y) ^ n = 1) :
    w ∈ K := by
  let f := QuotientGroup.mk' K.normalCore
  have hfn : f y ^ n = 1 := by rw [← map_pow, hy', map_one]
  have hfm : f w ^ m = 1 := by rw [← map_pow, hw, map_one]
  have hc : Commute (f w) (f y) := by
    rcases hs with hk | ⟨j, hj⟩
    · have he : f y = 1 := by
        apply MonoidHom.mem_ker.mp
        rw [show f.ker = K.normalCore from QuotientGroup.ker_mk' _, normalCore_eq_self]
        exact hy
      rw [he]
      exact Commute.one_right _
    rw [index_eq_card] at hj
    by_cases hij : i = j
    · subst j
      rw [eq_one_of_coprime_order hfm (coprime_of_disjoint_support disjoint_compl_left hm hj)]
      exact Commute.one_left _
    rw [eq_one_of_coprime_order hfn (coprime_of_disjoint_support (hσ.2.1 i j hij) hn hj)]
    exact Commute.one_right _
  have he := congrArg f hwy
  rw [map_pow, map_mul, map_one, hc.mul_pow, hfn, mul_one] at he
  apply K.normalCore_le
  rw [← QuotientGroup.ker_mk' K.normalCore, MonoidHom.mem_ker]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (coprime_of_disjoint_support disjoint_compl_left hm hn)
    (orderOf_dvd_of_pow_eq_one hfm) (orderOf_dvd_of_pow_eq_one he))

/-- Let `σ` partition the primes. Suppose `y` lies in a `σ`-subnormal subgroup `S` of a
finite group and is killed by a natural number supported on block `i`. If `x⁻¹ * (y * x * y⁻¹)`
belongs to a subgroup of order supported outside that block, then it belongs to `S`. -/
public theorem difference_mem_of_sigmaSubnormal [Finite G] (hσ : IsPrimePartition σ)
    {S P : Subgroup G} (hs : IsSigmaSubnormal σ S) {n : ℕ} (hn : IsPiNumber (σ i) n)
    (hp : IsPiSubgroup (σ i)ᶜ P) {x y : G} (hy : y ∈ S) (hy' : y ^ n = 1)
    (hw : x⁻¹ * (y * x * y⁻¹) ∈ P) : x⁻¹ * (y * x * y⁻¹) ∈ S := by
  let w := x⁻¹ * (y * x * y⁻¹)
  have hwm : w ^ Nat.card P = 1 :=
    congrArg P.subtype (pow_card_eq_one' (x := (⟨w, hw⟩ : P)))
  have hwy : (w * y) ^ n = 1 := by
    rw [show w * y = x⁻¹ * y * (x⁻¹)⁻¹ by unfold w; group, conj_pow, hy']
    simp
  obtain ⟨l, K, h0, ht, step⟩ := hs
  have hyK (k : ℕ) (hk : k ≤ l) : y ∈ K k := by
    induction k with
    | zero => rwa [h0]
    | succ k ih => exact (step k hk).1 (ih (Nat.le_of_succ_le hk))
  have descend (k : ℕ) (hk : k ≤ l) (hwk : w ∈ K k) : w ∈ S := by
    induction k with
    | zero => rwa [h0] at hwk
    | succ k ih =>
      have hyk := hyK k (Nat.le_of_succ_le hk)
      let a : K (k + 1) := ⟨y, (step k hk).1 hyk⟩
      let b : K (k + 1) := ⟨w, hwk⟩
      exact ih (Nat.le_of_succ_le hk) (descend_step hσ (step k hk).2 hp hn
        (w := b) (y := a) hyk (Subtype.ext hy') (Subtype.ext hwm) (Subtype.ext hwy))
  exact descend l le_rfl (by rw [ht]; exact mem_top _)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Every power of a prime in `π` is a `π`-number.

Source: Mathlib, `Nat.prime_eq_prime_of_dvd_pow`. -/
public theorem piNumber_prime_pow {π : Set ℕ} (hp : p ∈ π) (k : ℕ) : IsPiNumber π (p ^ k) := by
  intro r hr hd
  rwa [Nat.prime_eq_prime_of_dvd_pow hr Fact.out hd]

variable [Finite G]

/-- A `p`-subgroup of a finite group is a `π`-subgroup when the prime `p` belongs to `π`.

Source: Mathlib, `IsPGroup.iff_card` and `Nat.prime_eq_prime_of_dvd_pow`. -/
public theorem piSubgroup_of_pGroup {π : Set ℕ} {P : Subgroup G} (hp : p ∈ π)
    (hP : IsPGroup p P) : IsPiSubgroup π P := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  unfold IsPiSubgroup
  rw [hk]
  exact piNumber_prime_pow hp k

omit [Finite G] in
/-- If `B ≤ P`, `y` normalizes `B`, and the order of `P` is coprime to the order of `y`,
then the subgroup generated by `B` and `y` meets `P` in `B`. -/
public theorem inf_sup_zpowers_of_coprime {P B : Subgroup G} {y : G} (hB : B ≤ P)
    (hn : zpowers y ≤ normalizer (B : Set G)) (hc : (Nat.card P).Coprime (orderOf y)) :
    P ⊓ (B ⊔ zpowers y) = B := by
  refine le_antisymm ?_ (le_inf hB le_sup_left)
  rintro x ⟨hx, h⟩
  change x ∈ (↑(B ⊔ zpowers y) : Set G) at h
  rw [coe_mul_of_right_le_normalizer_left _ _ hn] at h
  obtain ⟨b, hb, t, ht, rfl⟩ := h
  rw [← Nat.card_zpowers] at hc
  have h1 : t ∈ P ⊓ zpowers y := ⟨(P.mul_mem_cancel_left (hB hb)).mp hx, ht⟩
  rw [(disjoint_of_coprime_natCard hc).eq_bot, mem_bot] at h1
  change b * t ∈ B
  rwa [h1, mul_one]

private theorem exists_minimal_action (hpq : p ≠ q) {D : Subgroup G} {y : G}
    (hD : IsPGroup p D) (hy : ∃ k : ℕ, y ^ q ^ k = 1)
    (hn : ∀ z ∈ D, y * z * y⁻¹ ∈ D) (hc : ∀ z ∈ D, Commute (y ^ q) z)
    (hm : ∃ z ∈ D, ¬ Commute y z) :
    ∃ B ≤ D, zpowers y ≤ normalizer (B : Set G) ∧ IsSchmidtSubgroup (B ⊔ zpowers y) := by
  obtain ⟨B, hB⟩ := exists_minimal_of_wellFoundedLT (fun B : Subgroup G => B ≤ D ∧
    (∀ z ∈ B, y * z * y⁻¹ ∈ B) ∧ ∃ z ∈ B, ¬ Commute y z) ⟨D, le_rfl, hn, hm⟩
  obtain ⟨hb, hby, hmove⟩ := hB.prop
  refine ⟨B, hb, zpowers_le.mpr (mem_normalizer_fintype hby),
    isSchmidtSubgroup_of_minimal_action hpq (hD.to_le hb) hy hby
      (fun z hz => hc z (hb hz)) hmove ?_⟩
  intro C hC hCy z hz
  by_contra hne
  exact hB.not_prop_of_lt hC ⟨hC.le.trans hb, hCy, z, hz, hne⟩

/-- Let `σ` partition the primes and let `G` be a finite group with all Schmidt subgroups
`σ`-subnormal. In any surjective image killing the product of the block cores, let a
`q`-element `x` normalize a `p`-subgroup `A`, where `p` and `q` are distinct primes.
If `x ^ q` centralizes `A`, so does `x`. -/
public theorem commute_of_kills_block_cores (hσ : IsPrimePartition σ)
    (hG : ∀ S : Subgroup G, IsSchmidtSubgroup S → IsSigmaSubnormal σ S)
    {f : G →* H} (hf : Function.Surjective f) (hker : (⨆ j, piCore (σ j) G) ≤ f.ker)
    (hpq : p ≠ q) {A : Subgroup H} {x : H} (hA : IsPGroup p A)
    (hx : ∃ k : ℕ, x ^ q ^ k = 1) (hn : ∀ a ∈ A, x * a * x⁻¹ ∈ A)
    (hc : ∀ a ∈ A, Commute (x ^ q) a) : ∀ a ∈ A, Commute x a := by
  by_contra! hm
  obtain ⟨R, y, hR, -, ⟨k, hy⟩, hyR, -, w, hw, hyw, hmove⟩ :=
    exists_lift_moving_image hf hpq hA hx hn hc hm
  let D := R ⊓ centralizer {y ^ q}
  have hD : IsPGroup p D := hR.to_le inf_le_left
  have hwD : w ∈ D := ⟨hw, mem_centralizer_singleton_iff.mpr hyw.symm⟩
  have hyD (z) (hz : z ∈ D) : y * z * y⁻¹ ∈ D := by
    have hz' := mem_centralizer_singleton_iff.mp hz.2
    have he := Commute.self_pow y q
    exact ⟨hyR z hz.1, mem_centralizer_singleton_iff.mpr ((he.mul_left hz').mul_left he.inv_left)⟩
  obtain ⟨B, hB, hnorm, hS⟩ := exists_minimal_action hpq hD ⟨k, hy⟩ hyD
    (fun z hz => (mem_centralizer_singleton_iff.mp hz.2).symm)
    ⟨w, hwD, fun h => hmove (h.map f)⟩
  have hsub := hG _ hS
  obtain ⟨r, hp⟩ := hσ.2.2 p Fact.out
  obtain ⟨s, hq⟩ := hσ.2.2 q Fact.out
  have hpk : piCore (σ r) G ≤ f.ker := (le_iSup (fun j => piCore (σ j) G) r).trans hker
  have hb := piSubgroup_of_pGroup hp (hD.to_le hB)
  have hyS : y ∈ B ⊔ zpowers y := mem_sup_right (mem_zpowers _)
  apply hmove
  by_cases hrs : r = s
  · subst s
    have hz : IsPiSubgroup (σ r) (zpowers y) := by
      unfold IsPiSubgroup
      rw [Nat.card_zpowers]
      exact piNumber_of_dvd (piNumber_prime_pow hq k) (orderOf_dvd_of_pow_eq_one hy)
    have hle := le_piCore_of_sigmaSubnormal hσ hsub le_rfl (by rw [subgroupOf_self]; infer_instance)
      (piSubgroup_sup hnorm hb hz)
    rw [MonoidHom.mem_ker.mp (hpk (hle hyS))]
    exact Commute.one_left _
  have hbn : (B.subgroupOf (B ⊔ zpowers y)).Normal :=
    (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr (sup_le le_normalizer hnorm)
  have hbk := (le_piCore_of_sigmaSubnormal hσ hsub le_sup_left hbn hb).trans hpk
  have hpi := piSubgroup_of_pGroup (show p ∈ (σ s)ᶜ from
    Set.disjoint_left.mp (hσ.2.1 r s hrs) hp) hD
  have hpow := piNumber_prime_pow hq k
  have hw' := D.mul_mem (D.inv_mem hwD) (hyD w hwD)
  have hd := difference_mem_of_sigmaSubnormal hσ hsub hpow hpi hyS hy hw'
  have hinf := inf_sup_zpowers_of_coprime hB hnorm
    ((coprime_of_disjoint_support disjoint_compl_left hpi hpow).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one hy))
  have he := MonoidHom.mem_ker.mp (hbk (hinf.le ⟨hw', hd⟩))
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at he
  exact he.symm

end MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal
