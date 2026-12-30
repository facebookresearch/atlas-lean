/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31
public import MathlibExt.GroupTheory.SigmaSubnormal
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Transfer
import MathlibExt.GroupTheory.TwoAutomorphismSquare.SylowTwo

/-!
# Block cores along σ-subnormal chains

In the finite-group setting of `le_piCore_of_sigmaSubnormal`, consider a primary step
whose normal-core index is supported on the block being tracked. Modulo the upper term's
block core, the image of the lower term's block core centralizes the image of the step's
normal core. Transfer in this centralizer gives the containment. For a different block,
coprimality reduces the argument to a normal step.
-/

open Subgroup
open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared

namespace MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal

variable {G H I : Type} [Group G] [Group H] {π τ : Set ℕ} {σ : I → Set ℕ}

/-- A divisor of a `π`-number is a `π`-number.

Source: Mathlib, `dvd_trans`. -/
public theorem piNumber_of_dvd {m n : ℕ} (hn : IsPiNumber π n) (h : m ∣ n) : IsPiNumber π m :=
  fun p hp hpm => hn p hp (hpm.trans h)

/-- A product of two `π`-numbers is a `π`-number.

Source: Mathlib, `Nat.Prime.dvd_mul`. -/
public theorem piNumber_mul {m n : ℕ} (hm : IsPiNumber π m) (hn : IsPiNumber π n) :
    IsPiNumber π (m * n) := fun p hp h => (hp.dvd_mul.mp h).elim (hm p hp) (hn p hp)

/-- Numbers supported on disjoint sets of primes are coprime.

Source: Mathlib, `Nat.coprime_of_dvd'`. -/
public theorem coprime_of_disjoint_support {m n : ℕ} (h : Disjoint π τ)
    (hm : IsPiNumber π m) (hn : IsPiNumber τ n) : m.Coprime n :=
  Nat.coprime_of_dvd' fun p hp hpm hpn =>
    (Set.disjoint_left.mp h (hm p hp hpm) (hn p hp hpn)).elim

/-- A normal `π`-subgroup lies in the `π`-core. -/
private theorem le_piCore {A : Subgroup G} (hN : A.Normal) (hA : IsPiSubgroup π A) :
    A ≤ piCore π G := le_sSup (s := {N : Subgroup G | N.Normal ∧ IsPiSubgroup π N}) ⟨hN, hA⟩

/-- The `π`-core is invariant under every automorphism. -/
public instance piCore_characteristic (π : Set ℕ) (G : Type) [Group G] :
    (piCore π G).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e
  refine sSup_le ?_
  intro A hA
  obtain ⟨hn, ha⟩ : A.Normal ∧ IsPiSubgroup π A := hA
  exact map_le_iff_le_comap.mp (le_piCore (hn.map _ e.surjective)
    (piNumber_of_dvd ha (card_map_dvd A _)))

/-- The join of two `π`-subgroups is a `π`-subgroup when the second normalizes the first. -/
public theorem piSubgroup_sup {A B : Subgroup G} (hn : B ≤ normalizer (A : Set G))
    (hA : IsPiSubgroup π A) (hB : IsPiSubgroup π B) : IsPiSubgroup π (A ⊔ B) := by
  have h := A.relIndex_mul_card (A ⊔ B)
  rw [inf_eq_left.mpr le_sup_left, TwoAutomorphismSquare.relIndex_sup_left_of_le_normalizer hn] at h
  unfold IsPiSubgroup
  rw [← h]
  exact piNumber_mul (piNumber_of_dvd hB (A.relIndex_dvd_card B)) hA

variable [Finite G]

/-- A join of normal `π`-subgroups of a finite group is a `π`-subgroup. -/
public theorem piSubgroup_sSup (s : Set (Subgroup G))
    (h : ∀ A ∈ s, A.Normal ∧ IsPiSubgroup π A) : IsPiSubgroup π (sSup s) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [sSup_empty]
    intro p hp hd
    rw [card_bot] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert A s _ _ ih =>
    obtain ⟨hn, ha⟩ := h A (Set.mem_insert A s)
    rw [sSup_insert]
    exact piSubgroup_sup le_normalizer_of_normal ha
      (ih fun B hb => h B (Set.mem_insert_of_mem A hb))

/-- For a finite group the `π`-core is itself a `π`-subgroup. -/
public theorem piSubgroup_piCore (π : Set ℕ) (G : Type) [Group G] [Finite G] :
    IsPiSubgroup π (piCore π G) := piSubgroup_sSup _ fun _ h => h

private theorem le_piCore_of_normal_step {A C : Subgroup G} [C.Normal] (hAC : A ≤ C)
    (hn : (A.subgroupOf C).Normal) (hA : IsPiSubgroup π A) : A ≤ piCore π G := by
  have h : IsPiSubgroup π (A.subgroupOf C) := by
    unfold IsPiSubgroup
    rw [Nat.card_congr (subgroupOfEquivOfLe hAC).toEquiv]
    exact hA
  have hle := map_mono (f := C.subtype) (le_piCore hn h)
  rw [map_subgroupOf_eq_of_le hAC] at hle
  exact hle.trans (le_piCore inferInstance
    (piNumber_of_dvd (piSubgroup_piCore π C) (card_map_dvd _ _)))

open scoped IsMulCommutative in
/-- Let `E` be a normal subgroup of a finite group. If the index of its center is a
`π`-number, then every `π`-subgroup contained in `E` lies in the ambient `π`-core. -/
public theorem le_piCore_of_center_index {A E : Subgroup G} [E.Normal] (ha : A ≤ E)
    (hA : IsPiSubgroup π A) (he : IsPiNumber π (center E).index) : A ≤ piCore π G := by
  let f := (powMonoidHom (Nat.card A)).comp (MonoidHom.transferCenterPow E)
  have mem (x : E) : x ∈ f.ker ↔ x ^ ((center E).index * Nat.card A) = 1 := by
    rw [MonoidHom.mem_ker, pow_mul]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hchar : f.ker.Characteristic := by
    refine characteristic_iff_le_comap.mpr fun e x hx => (mem (e x)).mpr ?_
    rw [← map_pow, (mem x).mp hx, map_one]
  have hker : IsPiSubgroup π f.ker := by
    intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    apply piNumber_mul he hA p hp
    rw [← hx, ← Subgroup.orderOf_coe]
    exact orderOf_dvd_of_pow_eq_one ((mem x).mp x.2)
  refine le_trans (b := f.ker.map E.subtype) ?_
    (le_piCore inferInstance (piNumber_of_dvd hker (card_map_dvd _ _)))
  intro x hx
  refine ⟨⟨x, ha hx⟩, (mem _).mpr ?_, rfl⟩
  rw [mul_comm, pow_mul]
  have hx' : (⟨x, ha hx⟩ : E) ^ Nat.card A = 1 :=
    Subtype.ext (congrArg A.subtype (pow_card_eq_one' (x := (⟨x, hx⟩ : A))))
  rw [hx', one_pow]

omit [Finite G] in
private theorem comap_piCore_le {f : G →* H} [Finite H] (h : IsPiSubgroup π f.ker) :
    (piCore π H).comap f ≤ piCore π G := by
  refine le_piCore inferInstance ?_
  let A := (piCore π H).comap f
  have hcard := f.ker.relIndex_mul_card A
  rw [relIndex_ker, inf_eq_left.mpr (ker_le_comap f _)] at hcard
  change IsPiNumber π (Nat.card A)
  rw [← hcard]
  exact piNumber_mul (piNumber_of_dvd (piSubgroup_piCore π H)
    (card_dvd_of_le (map_le_iff_le_comap.mpr (le_refl A)))) h

private theorem le_piCore_of_primary_index {A C : Subgroup G} [C.Normal]
    (hA : IsPiSubgroup π A) (hc : IsPiNumber π C.index)
    (hn : ∀ a ∈ A, ∀ c ∈ C, c * a * c⁻¹ ∈ A) : A ≤ piCore π G := by
  have hAC : A ⊓ C ≤ piCore π G := by
    refine le_piCore_of_normal_step inf_le_right ?_
      (piNumber_of_dvd hA (card_dvd_of_le inf_le_left))
    exact (normal_subgroupOf_iff inf_le_right).mpr fun a c ha hc =>
      ⟨hn a ha.1 c hc, C.mul_mem (C.mul_mem hc ha.2) (C.inv_mem hc)⟩
  let f := QuotientGroup.mk' (piCore π G)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hk : f.ker = piCore π G := QuotientGroup.ker_mk' _
  have hC := (inferInstance : C.Normal).map f hf
  let E := centralizer (C.map f : Set (G ⧸ piCore π G))
  have hcE : (C.map f).subgroupOf E ≤ center E := by
    intro x hx
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp y.2 x hx).symm
  have hindex : IsPiNumber π (center E).index :=
    piNumber_of_dvd hc ((index_dvd_of_le hcE).trans
      (((C.map f).relIndex_dvd_index_of_normal E).trans (C.index_map_dvd hf)))
  have hAE : A.map f ≤ E := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨c, hc, rfl⟩
    have hmem : c * a * c⁻¹ * a⁻¹ ∈ A ⊓ C := by
      refine ⟨A.mul_mem (hn a ha c hc) (A.inv_mem ha), ?_⟩
      rw [mul_assoc (c * a), mul_assoc, ← mul_assoc a]
      exact C.mul_mem hc ((inferInstance : C.Normal).conj_mem _ (C.inv_mem hc) a)
    have heq := MonoidHom.mem_ker.mp (hk.ge (hAC hmem))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at heq
    exact heq
  have hle := le_piCore_of_center_index hAE
    (piNumber_of_dvd hA (card_map_dvd A f)) hindex
  exact (map_le_iff_le_comap.mp hle).trans
    (comap_piCore_le (hk.symm ▸ piSubgroup_piCore π G))

private theorem le_piCore_of_step (hσ : IsPrimePartition σ) {i : I} {A K : Subgroup G}
    (hA : IsPiSubgroup (σ i) A) (hak : A ≤ K) (hn : (A.subgroupOf K).Normal)
    (hs : K.Normal ∨ IsSigmaPrimary σ K.normalCore.index) : A ≤ piCore (σ i) G := by
  rcases hs with hK | ⟨j, hj⟩
  · exact le_piCore_of_normal_step hak hn hA
  have hconj := (normal_subgroupOf_iff hak).mp hn
  by_cases hij : i = j
  · subst j
    exact le_piCore_of_primary_index hA hj fun a ha c hc =>
      hconj a c ha (K.normalCore_le hc)
  have hco := coprime_of_disjoint_support (hσ.2.1 i j hij) hA hj
  have hle : A ≤ K.normalCore := by
    have he := Nat.eq_one_of_dvd_coprimes hco (K.normalCore.relIndex_dvd_card A)
      (K.normalCore.relIndex_dvd_index_of_normal A)
    intro a ha
    exact (index_eq_one.mp he).ge (mem_top (⟨a, ha⟩ : A))
  exact le_piCore_of_normal_step hle ((normal_subgroupOf_iff hle).mpr fun a c ha hc =>
    hconj a c ha (K.normalCore_le hc)) hA

/-- Let `σ` partition the primes. In a finite group, if `A` has order supported on `σ i`
and is normal in a `σ`-subnormal subgroup, then `A` lies in the ambient `σ i`-core. -/
public theorem le_piCore_of_sigmaSubnormal (hσ : IsPrimePartition σ) {i : I} {A S : Subgroup G}
    (hs : IsSigmaSubnormal σ S) (ha : A ≤ S) (hn : (A.subgroupOf S).Normal)
    (hA : IsPiSubgroup (σ i) A) : A ≤ piCore (σ i) G := by
  obtain ⟨n, K, h0, ht, hstep⟩ := hs
  have climb (k : ℕ) (hk : k ≤ n) : ∃ B : Subgroup G, A ≤ B ∧ B ≤ K k ∧
      (B.subgroupOf (K k)).Normal ∧ IsPiSubgroup (σ i) B := by
    induction k with
    | zero => rw [h0]; exact ⟨A, le_rfl, ha, hn, hA⟩
    | succ k ih =>
      obtain ⟨B, hab, hb, hbn, hB⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hle, h⟩ := hstep k hk
      let L := K (k + 1)
      have hbl : B ≤ L := hb.trans hle
      have hsub := subgroupOf_mono L hb
      have hnormal : ((B.subgroupOf L).subgroupOf ((K k).subgroupOf L)).Normal :=
        (normal_subgroupOf_iff hsub).mpr fun b c hb' hc =>
          (normal_subgroupOf_iff hb).mp hbn b c hb' hc
      have hpi : IsPiSubgroup (σ i) (B.subgroupOf L) := by
        unfold IsPiSubgroup
        rw [Nat.card_congr (subgroupOfEquivOfLe hbl).toEquiv]
        exact hB
      have hmap := map_mono (f := L.subtype) (le_piCore_of_step hσ hpi hsub hnormal h)
      rw [map_subgroupOf_eq_of_le hbl] at hmap
      refine ⟨_, hab.trans hmap, map_subtype_le _, ?_,
        piNumber_of_dvd (piSubgroup_piCore (σ i) L) (card_map_dvd _ _)⟩
      change (((piCore (σ i) L).map L.subtype).subgroupOf L).Normal
      rw [subgroupOf, comap_map_eq_self_of_injective L.subtype_injective]
      infer_instance
  obtain ⟨B, hab, hb, hbn, hB⟩ := climb n le_rfl
  rw [ht] at hb hbn
  exact hab.trans (le_piCore_of_normal_step hb hbn hB)

end MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal
