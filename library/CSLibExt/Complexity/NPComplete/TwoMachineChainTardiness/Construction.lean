/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.LateOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# Scheduling a compatible set

Run the selected chains one column at a time. In each edge window, place its
selected endpoint, if any, first. Thus even the later marker finishes within one
slot of the first column's end. The other chains run serially.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

namespace Shop

variable {d : Shop} {S : Finset (Fin d.n)}

private theorem column_order (hc : S.card = d.k) (hs : d.Compatible S) (r : ℕ) :
    ∃ e : S ≃ Fin d.k, ∀ v : S, r < d.m → d.weight v.val r = 1 → (e v).val = 0 := by
  let e := equivFinOfCardEq hc
  by_cases h : ∃ v : S, r < d.m ∧ d.weight v.val r = 1
  · obtain ⟨v, hr, hv⟩ := h
    let z : Fin d.k := ⟨0, Nat.zero_lt_of_lt (e v).isLt⟩
    refine ⟨e.trans (Equiv.swap (e v) z), fun u _ hu => ?_⟩
    have eq : u = v := by
      by_contra hne
      have hne' : u.val ≠ v.val := fun h => hne (Subtype.ext h)
      have hsub : ({u.val, v.val} : Finset _) ⊆ S :=
        insert_subset u.property (singleton_subset_iff.mpr v.property)
      have hle := (sum_le_sum_of_subset (f := fun w : Fin d.n => d.weight w r) hsub).trans (hs r hr)
      simp [hne', hu, hv] at hle
    subst u
    simp [z]
  · exact ⟨e, fun v hr hv => (h ⟨v, hr, hv⟩).elim⟩

private theorem within (d : Shop) {i j : ℕ} (h : i < j) (a : Fin d.k) :
    d.k * i + a.val < d.k * j := by
  have := Nat.mul_le_mul_left d.k h
  rw [Nat.mul_succ] at this
  omega

private theorem valid_columns (e : ℕ → S ≃ Fin d.k) (l : ↥(Sᶜ : Finset (Fin d.n)) ≃ Fin (d.n - d.k))
    (s : d.Starts)
    (ha : ∀ v (hv : v ∈ S) j, s v j =
      d.k * j + (e ((j - d.pad) / 2) ⟨v, hv⟩).val)
    (hb : ∀ v (hv : v ∈ Sᶜ) j, s v j =
      (d.k + (l ⟨v, hv⟩).val) * d.len + j) :
    d.Valid s := by
  have left (v : Fin d.n) (hv : v ∈ S) (i : ℕ) (hi : i < d.len) : s v i < d.k * d.len := by
    rw [ha v hv]
    exact d.within hi _
  have right (v : Fin d.n) (hv : v ∉ S) (i : ℕ) : d.k * d.len ≤ s v i := by
    rw [hb v (mem_compl.mpr hv), Nat.add_mul]
    omega
  constructor
  · intro v w i j hi hj h
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [ha v hv, ha w hw] at h
      have he : i = j := by
        rcases lt_trichotomy i j with hlt | he | hgt
        · have := d.within hlt (e ((i - d.pad) / 2) ⟨v, hv⟩)
          omega
        · exact he
        · have := d.within hgt (e ((j - d.pad) / 2) ⟨w, hw⟩)
          omega
      subst j
      exact ⟨congrArg Subtype.val ((e _).injective (Fin.ext (Nat.add_left_cancel h))), rfl⟩
    · exact ((left v hv i hi).not_ge (h.symm ▸ right w hw j)).elim
    · exact ((left w hw j hj).not_ge (h ▸ right v hv i)).elim
    · rw [hb v (mem_compl.mpr hv), hb w (mem_compl.mpr hw)] at h
      have hi' := congrArg (· % d.len) h
      rw [Nat.add_comm _ i, Nat.add_comm _ j, Nat.mul_comm _ d.len, Nat.mul_comm _ d.len,
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt hj] at hi'
      subst j
      have he := Nat.eq_of_mul_eq_mul_right d.len_pos (Nat.add_right_cancel h)
      exact ⟨congrArg Subtype.val (l.injective (Fin.ext (Nat.add_left_cancel he))), rfl⟩
  · intro v i j hij _
    by_cases hv : v ∈ S
    · rw [ha v hv, ha v hv]
      exact (d.within hij _).trans_le (Nat.le_add_right ..)
    · rw [hb v (mem_compl.mpr hv), hb v (mem_compl.mpr hv)]
      omega

/-- A set of size `k` containing at most one endpoint per edge gives a feasible shop. -/
theorem feasible_of_compatible (hc : S.card = d.k) (hs : d.Compatible S) :
    MultiprocessorTaskOpenShopChainsTardinessFeasible d.instanceOf := by
  have hk : d.k ≤ d.n := by simpa [hc] using S.card_le_univ
  choose e he using column_order hc hs
  have hl : Sᶜ.card = d.n - d.k := by rw [card_compl, hc, Fintype.card_fin]
  let l := equivFinOfCardEq hl
  let s : d.Starts := fun v j =>
    if hv : v ∈ S then d.k * j + (e ((j - d.pad) / 2) ⟨v, hv⟩).val
    else (d.k + (l ⟨v, mem_compl.mpr hv⟩).val) * d.len + j
  have ha (v : Fin d.n) (hv : v ∈ S) (j : ℕ) :
      s v j = d.k * j + (e ((j - d.pad) / 2) ⟨v, hv⟩).val := by simp [s, hv]
  have hb (v : Fin d.n) (hv : v ∈ Sᶜ) (j : ℕ) :
      s v j = (d.k + (l ⟨v, hv⟩).val) * d.len + j := by simp [s, mem_compl.mp hv]
  refine d.feasible_iff.mpr ⟨s, valid_columns e l s ha hb, ?_⟩
  have free (v : Fin d.n) (hv : v ∈ S) : d.cost s v = 0 := by
    have ht (j : ℕ) (hj : j < d.len) : s v j < d.k * d.len := by
      rw [ha v hv]
      exact d.within hj _
    refine free_cost v (fun j hj => (ht j hj).trans_le (Nat.mul_le_mul_right _ hk))
      ?_ (ht _ (by have := d.len_pos; omega))
    intro r hr
    rw [ha v hv, mark_div, mark, limit]
    have hw := d.weight_le v r
    by_cases h : d.weight v r = 1
    · rw [h, he r ⟨v, hv⟩ hr h]
      omega
    · rw [show d.weight v r = 0 by omega, Nat.add_zero, Nat.mul_succ]
      have := (e r ⟨v, hv⟩).isLt
      omega
  rw [← sum_compl_add_sum S, sum_eq_zero free, add_zero, ← d.sum_price hk]
  have hz : ∑ i ∈ range d.k, d.price i = 0 :=
    sum_eq_zero fun i hi => by simp [price, mem_range.mp hi]
  conv_rhs => arg 1; rw [← Nat.add_sub_of_le hk]
  rw [sum_range_add, hz, zero_add, ← sum_finset_coe, ← Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  exact Fintype.sum_equiv l _ _ fun v =>
    serial_cost v.val (Nat.le_add_right ..) (by have := (l v).isLt; omega) (hb v.val v.property)

end Shop

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
