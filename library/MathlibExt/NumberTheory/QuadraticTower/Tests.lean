/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Kummer

/-!
# Independent square-class tests at split primes
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

section Tests

variable {ι A : Type*} [CommGroup A]

def tests (F : ι → Subgroup A) (S : Finset ι) : Subgroup A where
  carrier := {x | ∀ i ∈ S, x ∈ F i}
  one_mem' := fun _ _ => one_mem _
  mul_mem' := fun hx hy i hi => mul_mem (hx i hi) (hy i hi)
  inv_mem' := fun hx i hi => inv_mem (hx i hi)

variable {F : ι → Subgroup A} {S J : Finset ι} {U V : Subgroup A}

theorem test_mem {x : A} : x ∈ tests F S ↔ ∀ i ∈ S, x ∈ F i := Iff.rfl

@[simp] theorem tests_empty (F : ι → Subgroup A) : tests F ∅ = ⊤ := by
  ext; simp [test_mem]

@[simp] theorem tests_insert [DecidableEq ι] (F : ι → Subgroup A) (S : Finset ι) (i : ι) :
    tests F (insert i S) = F i ⊓ tests F S := by ext; simp [test_mem]

private theorem tests_union [DecidableEq ι] (F : ι → Subgroup A) (S J : Finset ι) :
    tests F (S ∪ J) = tests F S ⊓ tests F J := by
  ext x
  simp only [test_mem, mem_union, Subgroup.mem_inf]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem rel_mono (W : Subgroup A) (h : U ≤ V) (hn : W.relIndex V ≠ 0) :
    W.relIndex U ≤ W.relIndex V := Subgroup.relIndex_le_of_le_right h hn

theorem tests_bound {d : ι → ℕ}
    (h : ∀ i ∈ S, (F i).relIndex U ≠ 0 ∧ (F i).relIndex U ≤ d i) :
    (tests F S).relIndex U ≠ 0 ∧ (tests F S).relIndex U ≤ ∏ i ∈ S, d i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨h₁, h₂⟩ := h a (mem_insert_self ..)
    obtain ⟨h₃, h₄⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [tests_insert, prod_insert ha]
    exact ⟨Subgroup.relIndex_inf_ne_zero h₁ h₃,
      Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul h₂ h₄)⟩

theorem tests_bound_two (h : ∀ i ∈ S, (F i).relIndex U ∣ 2) :
    (tests F S).relIndex U ≠ 0 ∧ (tests F S).relIndex U ≤ 2 ^ #S := by
  simpa using tests_bound (d := fun _ => 2) (F := F) (U := U) (S := S) fun i hi =>
    ⟨ne_zero_of_dvd_ne_zero (by decide) (h i hi), Nat.le_of_dvd (by decide) (h i hi)⟩

theorem tests_subset_full (h : ∀ i ∈ S, (F i).relIndex U ∣ 2)
    (hf : (tests F S).relIndex U = 2 ^ #S) (hJ : J ⊆ S) :
    (tests F J).relIndex U = 2 ^ #J := by
  classical
  refine (tests_bound_two (fun i hi => h i (hJ hi))).2.antisymm ?_
  have h₁ := (tests_bound_two (S := S \ J) (fun i hi => h i (mem_sdiff.mp hi).1)).2
  have h₂ : (tests F S).relIndex U ≤ (tests F J).relIndex U * (tests F (S \ J)).relIndex U := by
    rw [← show tests F (J ∪ S \ J) = tests F S from by
      rw [show J ∪ S \ J = S from union_sdiff_of_subset hJ], tests_union]
    exact Subgroup.relIndex_inf_le
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ h₁)
  have hc : #J + #(S \ J) = #S := by
    rw [card_sdiff_of_subset hJ]
    exact Nat.add_sub_of_le (card_le_card hJ)
  rw [hf, ← hc, pow_add] at h₃
  exact Nat.le_of_mul_le_mul_right h₃ (by positivity)

theorem eq_of_index_le (h : V ≤ U) (h₁ : V.relIndex U ≠ 0) (h₂ : V.relIndex U ≤ 1) :
    V = U := le_antisymm h (Subgroup.relIndex_eq_one.mp (by omega))

end Tests

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

theorem square_SU {a : Kˣ} {S : Finset (PrimeAt K)} (ha : a ∈ SU S) :
    a ∈ squares (SU S) ↔ a ∈ squares ⊤ := by
  refine ⟨fun h => Subgroup.map_mono le_top h, fun h => ?_⟩
  obtain ⟨y, _, rfl⟩ := mem_squares.mp h
  exact sq_mem (su_of_sq ha)

omit [NumberField K] in
private theorem radicand_pair' {a : Kˣ} {U V : Subgroup Kˣ}
    (h : ∀ b ∈ V, b ∈ squares U ∨ b * a ∈ squares U) (ha : a ∈ U) :
    (squares U).relIndex V ∣ 2 := by
  by_cases ht : V ≤ squares U
  · rw [Subgroup.relIndex_eq_one.mpr ht]; exact one_dvd _
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp ht
  have hba := (h b hb).resolve_left hb'
  refine Subgroup.relIndex_dvd_two_iff.mpr ⟨b, hb, fun x hx => ?_⟩
  rcases h x hx with h1 | h2
  · exact Or.inr h1
  left
  have hh := (squares U).div_mem ((squares U).mul_mem h2 hba) (sq_mem ha)
  rw [mul_mul_mul_comm, ← sq, mul_div_cancel_right] at hh
  exact hh

private theorem aux_prime [IsGalois K L] [IsTotallyReal K] {σ : Gal(L/K)} (h : Quad σ)
    {S J : Finset (PrimeAt K)} (hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S)
    {a : Kˣ} (haS : a ∈ SU S) (ha : a ∉ squares ⊤) {z : Lˣ} (hz : z ^ 2 = incl K L a)
    (hidx : (tests locSq J).relIndex (SU S) = 2 ^ #J)
    (hJ : #J + 1 < finrank ℚ K + #S) :
    ∃ v ∉ S, v ∉ J ∧ #(fibre L v) = 2 ∧
      (locSq v).relIndex (tests locSq J ⊓ SU S) = 2 := by
  let V := tests locSq J ⊓ SU S
  have hex : ∃ b ∈ V, b ∉ squares ⊤ ∧ b * a ∉ squares ⊤ := by
    by_contra! hn
    have hpair : ∀ b ∈ V, b ∈ squares (SU S) ∨ b * a ∈ squares (SU S) := by
      intro b hb
      rw [square_SU hb.2, square_SU (mul_mem hb.2 haS)]
      exact or_iff_not_imp_left.mpr (hn _ hb)
    have hi := Nat.le_of_dvd (show 0 < 2 by decide) (radicand_pair' hpair haS)
    have hs : squares (SU S) ≤ V := by
      refine le_inf ?_ (squares_le _)
      rintro _ ⟨x, _, rfl⟩ v _
      exact sq_loc v x
    have hh := Subgroup.relIndex_mul_relIndex _ _ _ hs inf_le_right
    have he : V.relIndex (SU S) = 2 ^ #J := by rw [show V = _ from rfl,
      Subgroup.inf_relIndex_right, hidx]
    rw [he, sqIndex_SU] at hh
    have hle := Nat.mul_le_mul_right (2 ^ #J) hi
    rw [hh, ← pow_succ'] at hle
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hJ).not_ge hle
  obtain ⟨b, hb, hb₁, hb₂⟩ := hex
  obtain ⟨v, hv, hsp, hvb⟩ := h.separate hd haS ha hz hb.2 hb₁ hb₂
  have hU : V ≤ localUnits v := fun _ hx => local_unit_iff.mpr (hx.2 v hv)
  have hdv := unit_index_odd (mt (hd v) hv) hU
  refine ⟨v, hv, fun h' => hvb (hb.1 v h'), hsp, ?_⟩
  exact ((Nat.dvd_prime Nat.prime_two).mp hdv).resolve_left fun h1 =>
    hvb (Subgroup.relIndex_eq_one.mp h1 hb)

theorem aux_primes [IsGalois K L] [IsTotallyReal K] {σ : Gal(L/K)} (h : Quad σ)
    {S : Finset (PrimeAt K)} (hd : ∀ v : PrimeAt K, Dyadic v → v ∈ S)
    {a : Kˣ} (haS : a ∈ SU S) (ha : a ∉ squares ⊤) {z : Lˣ} (hz : z ^ 2 = incl K L a)
    (n : ℕ) (hn : n + 1 ≤ finrank ℚ K + #S) :
    ∃ J : Finset (PrimeAt K), Disjoint S J ∧ (∀ v ∈ J, #(fibre L v) = 2) ∧
      #J = n ∧ (tests locSq J).relIndex (SU S) = 2 ^ #J := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨J, hJ, hsp, hc, hidx⟩ := ih (by omega)
    obtain ⟨v, hv, hvJ, hsplit, hv2⟩ := aux_prime h hd haS ha hz hidx (by omega)
    refine ⟨insert v J, disjoint_insert_right.mpr ⟨hv, hJ⟩, ?_,
      by rw [card_insert_of_notMem hvJ, hc], ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hsplit
      · exact hsp _ hw
    · rw [tests_insert, ← Subgroup.relIndex_inf_mul_relIndex, hv2, hidx, card_insert_of_notMem hvJ,
        pow_succ']

end NumberField.QuadraticTower.Internal
