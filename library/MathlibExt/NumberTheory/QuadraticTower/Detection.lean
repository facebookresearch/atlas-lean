/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Tests

/-!
# Detection of global squares by local conditions
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

section

variable {S J I : Finset (PrimeAt K)}

open Classical in
private theorem even_tests_full (hS : Large S) (hd : Disjoint S J) (hi : I ⊆ J) :
    (tests evenAt I).relIndex (SU (S ∪ J)) = 2 ^ #I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert v I hv ih =>
    obtain ⟨hvJ, hIJ⟩ := insert_subset_iff.mp hi
    have hn : v ∉ S := fun h' => disjoint_left.mp hd h' hvJ
    obtain ⟨x, hx⟩ := hS v
    have hU : x ∈ SU (S ∪ J) := by
      apply mem_SU_iff.mpr
      intro w hw
      rw [mem_union, not_or] at hw
      rw [hx w hw.1, ite_eq_right (show w ≠ v from fun e => hw.2 (e.symm ▸ hvJ))]
    have hxI : x ∈ tests evenAt I := by
      intro w hw
      have hws : w ∉ S := fun h' => disjoint_left.mp hd h' (hIJ hw)
      rw [even_mem, hx w hws, ite_eq_right (show w ≠ v from fun e => hv (e ▸ hw))]
      exact dvd_zero _
    have hxv : x ∉ evenAt v := by simp [even_mem, hx v hn]
    have ht := Subgroup.relIndex_dvd_index_of_normal (evenAt v) (tests evenAt I ⊓ SU (S ∪ J))
    rw [idx_even] at ht
    have he := ((Nat.dvd_prime Nat.prime_two).mp ht).resolve_left fun he =>
      hxv (Subgroup.relIndex_eq_one.mp he ⟨hxI, hU⟩)
    rw [tests_insert, ← Subgroup.relIndex_inf_mul_relIndex, he, ih hIJ,
      card_insert_of_notMem hv, pow_succ']

private theorem local_test_dvd (hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S) (hj : Disjoint S J) :
    ∀ v ∈ J, (locSq v).relIndex (SU S) ∣ 2 := by
  intro v hv
  have hn : v ∉ S := fun h => disjoint_left.mp hj h hv
  exact unit_index_odd (mt (hd v) hn) (fun x hx => local_unit_iff.mpr (hx v hn))

private theorem relIndex_lower {A : Type*} [CommGroup A] {U V N E F : Subgroup A}
    (hu : U ≤ V) (hn : N ≤ V) (h0 : N.relIndex V ≠ 0) (he : N ⊔ U ≤ E) (hf : N ⊓ U ≤ F) :
    E.relIndex V * F.relIndex U ≤ N.relIndex V := by
  have hi0 := mt (Subgroup.relIndex_eq_zero_of_le_left (show N ≤ N ⊔ U from le_sup_left)) h0
  have h₁ := Subgroup.relIndex_le_of_le_left he hi0
  have hn' := mt (Subgroup.relIndex_eq_zero_of_le_right hu (H := N)) h0
  have h₂ := Subgroup.relIndex_le_of_le_left hf
    (show (N ⊓ U).relIndex U ≠ 0 by rwa [Subgroup.inf_relIndex_right])
  rw [Subgroup.inf_relIndex_right] at h₂
  rw [← Subgroup.relIndex_mul_relIndex N (N ⊔ U) _ le_sup_left (sup_le hn hu),
    Subgroup.relIndex_sup_left, mul_comm]
  exact Nat.mul_le_mul h₂ h₁

private theorem ev_subgroup_le (hj : Disjoint S J) (hi : I ⊆ J) : SU S ≤ tests evenAt I := by
  intro x hx v hv
  rw [even_mem, mem_SU_iff.mp hx v (fun h => disjoint_left.mp hj h (hi hv))]
  exact dvd_zero _

private theorem index_lower_pow {A : Type*} [CommGroup A] {U V N E F : Subgroup A} {i r : ℕ}
    (hu : U ≤ V) (hn : N ≤ V) (h0 : N.relIndex V ≠ 0) (he : N ≤ E) (he' : U ≤ E)
    (hf : N ⊓ U ≤ F) (h₁ : E.relIndex V = 2 ^ i) (h₂ : F.relIndex U = 2 ^ r) :
    2 ^ (i + r) ≤ N.relIndex V := by
  rw [pow_add, ← h₁, ← h₂]
  exact relIndex_lower hu hn h0 (sup_le he he') hf

open Classical in
private theorem norm_index_lower {N : Subgroup Kˣ} (hS : Large S) (hd : ∀ v :
    PrimeAt K, Dyadic v → v ∈ S)
    (hj : Disjoint S J) (ht : (tests locSq J).relIndex (SU S) = 2 ^ #J)
    (hN : N ≤ SU (S ∪ J)) (hN0 : N.relIndex (SU (S ∪ J)) ≠ 0) {R : Finset (PrimeAt K)}
    (hi : I ⊆ J) (hr : R ⊆ J) (he : N ≤ tests evenAt I) (hl : N ⊓ SU S ≤ tests locSq R) :
    2 ^ (#I + #R) ≤ N.relIndex (SU (S ∪ J)) := by
  exact index_lower_pow (U := SU S) (V := SU (S ∪ J)) (N := N) (E := tests evenAt I)
    (F := tests locSq R) (i := #I) (r := #R)
    (su_mono (S := S) (T := S ∪ J) (fun _ h => mem_union_left J h)) hN hN0 he
    (ev_subgroup_le hj hi) hl (even_tests_full hS hj hi)
    (tests_subset_full (ι := PrimeAt K) (A := Kˣ) (F := locSq (K := K)) (S := J)
      (J := R) (U := SU S) (local_test_dvd (K := K) (S := S) (J := J) hd hj) ht hr)

end

variable {S J : Finset (PrimeAt K)} [IsGalois K L] {σ : Gal(L/K)}

open Classical in
def singlePrimes (L : Type) [Field L] [NumberField L] [Algebra K L] (S : Finset (PrimeAt K)) :=
  S.filter fun v => #(fibre L v) = 1

private abbrev unramAt (L : Type) [Field L] [Algebra K L] (v : PrimeAt K) : Prop :=
  ∀ w : PrimeAt L, below K w = v → ram K w = 1

open Classical in
private theorem Quad.local_lower (h : Quad σ) (hS : Large S) (hd : ∀ v : PrimeAt K, Dyadic v →
    v ∈ S)
    (hj : Disjoint S J) (ht : (tests locSq J).relIndex (SU S) = 2 ^ #J)
    (hn : singlePrimes L (S ∪ J) ⊆ J)
    (hN0 : ((SU (above L (S ∪ J))).map (nm K L)).relIndex (SU (S ∪ J)) ≠ 0) :
    2 ^ #(singlePrimes L (S ∪ J)) ≤
      ((SU (above L (S ∪ J))).map (nm K L)).relIndex (SU (S ∪ J)) := by
  classical
  set D := singlePrimes L (S ∪ J)
  let I := D.filter (unramAt L)
  let R := D.filter (fun v => ¬ unramAt L v)
  have hc : #I + #R = #D := card_filter_add_card_filter_not _
  rw [← hc]
  refine norm_index_lower hS hd hj ht ?_ hN0 ((filter_subset _ D).trans hn)
    ((filter_subset _ D).trans hn) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h.nm_mem hx
  · rintro _ ⟨x, _, rfl⟩ v hv
    obtain ⟨w, rfl⟩ := exists_fibre L v
    obtain ⟨hv, hu⟩ := mem_filter.mp hv
    exact h.ord_nm_even (mem_filter.mp hv).2 (hu w rfl) x
  · rintro _ ⟨⟨x, _, rfl⟩, hx⟩ v hv
    obtain ⟨hv, hne⟩ := mem_filter.mp hv
    have hvS : v ∉ S := fun h' => disjoint_left.mp hj h' (hn hv)
    unfold unramAt at hne
    push Not at hne
    obtain ⟨w, rfl, hw⟩ := hne
    exact h.norm_loc_of_ram hw (mt (hd _) hvS) x (local_unit_iff.mpr (hx _ hvS))

open Classical in
theorem detect_square [IsTotallyReal K] (hS : Large S) (hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S)
    (hj : Disjoint S J) (ht : (tests locSq J).relIndex (SU S) = 2 ^ #J)
    {b : Kˣ} (hb : b ∈ SU (S ∪ J)) (hp : b ∈ PosAll K) (hl : b ∈ tests locSq S) :
    b ∈ squares (SU (S ∪ J)) := by
  rw [square_SU hb]
  by_contra hns
  obtain ⟨M, _, _, _, _, τ, hτ, z, hz⟩ := adjoin_sq hns
  have : IsTotallyReal M := hτ.totallyReal hns hp hz
  have he (w : PrimeAt M) (hw : below K w ∉ S ∪ J) : ram K w = 1 := by
    refine hτ.ram_one hz hns ?_ (mt (hd _) (fun h => hw (mem_union_left _ h)))
    rw [mem_SU_iff.mp hb _ hw]; exact dvd_zero _
  have hidx := hτ.norm_index (hS.mono subset_union_left) he b hb hns z hz
  have hh : singlePrimes M (S ∪ J) ⊆ J := by
    intro v hv
    obtain ⟨hv, hsingle⟩ := mem_filter.mp hv
    rcases mem_union.mp hv with hv | hv
    · have := hτ.split_of_loc hz hns (hl v hv)
      omega
    · exact hv
  change 2 * _ = 2 ^ #(singlePrimes M (S ∪ J)) at hidx
  have hpos : 0 < 2 ^ #(singlePrimes M (S ∪ J)) := by positivity
  have hlow := hτ.local_lower hS hd hj ht hh (by omega)
  omega

end NumberField.QuadraticTower.Internal
