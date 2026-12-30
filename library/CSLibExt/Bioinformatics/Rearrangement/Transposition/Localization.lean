/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.CycleSurgery
import Mathlib.Tactic.Linarith

/-!
# Localizing the change of odd-cycle count

If the old and new permutations preserve a marked set and agree outside it, the unmarked cycles
are unchanged. The change in total odd mass therefore equals the change on the marked set.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm

section
variable {α β : Type*} [Fintype α] [Fintype β]

private lemma cls_map_invariant {σ : Perm α} {τ : Perm β} (e : α ↪ β)
    (h : ∀ x, τ (e x) = e (σ x)) (x : α) :
    cls (SameCycle.setoid τ) (e x) = (cls (SameCycle.setoid σ) x).map e := by
  ext b
  rw [mem_cls, Finset.mem_map]
  constructor
  · intro hb
    obtain ⟨k, rfl⟩ := (hb : τ.SameCycle (e x) b).exists_nat_pow_eq
    have iter (m : ℕ) : (τ ^ m) (e x) = e ((σ ^ m) x) := by
      induction m with
      | zero => simp
      | succ m ih => simp only [pow_succ', Perm.mul_apply, ih, h]
    exact ⟨(σ ^ k) x, mem_cls.2 (show σ.SameCycle x _ from ⟨k, by simp⟩), (iter k).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact (sameCycle_iff_of_embed e h).2 (mem_cls.1 hy)

/-- Updating only an invariant embedded set changes ambient odd mass by the change on that set. -/
lemma oddMass_local_change {σ σ' : Perm α} {τ τ' : Perm β} (e : α ↪ β)
    (h : ∀ x, τ (e x) = e (σ x)) (h' : ∀ x, τ' (e x) = e (σ' x))
    (hout : ∀ b ∉ Finset.univ.map e, τ' b = τ b) :
    oddMass (SameCycle.setoid τ') + oddMass (SameCycle.setoid σ) =
      oddMass (SameCycle.setoid τ) + oddMass (SameCycle.setoid σ') := by
  classical
  let U := Finset.univ.map e
  have outnext (b : β) (hb : b ∉ U) : τ b ∉ U := by
    intro he
    obtain ⟨a, _, ha⟩ := Finset.mem_map.1 he
    apply hb
    refine Finset.mem_map.2 ⟨σ⁻¹ a, Finset.mem_univ _, τ.injective ?_⟩
    simpa only [h, show σ (σ⁻¹ a) = a from σ.apply_symm_apply a] using ha
  have iter (b : β) (hb : b ∉ U) (k : ℕ) : (τ ^ k) b ∉ U ∧ (τ' ^ k) b = (τ ^ k) b := by
    induction k with
    | zero => simpa only [pow_zero, Perm.one_apply, and_true] using hb
    | succ k ih =>
      simp only [pow_succ', Perm.mul_apply, ih.2]
      exact ⟨outnext _ ih.1, hout _ ih.1⟩
  have co (b : β) (hb : b ∉ U) : cls (SameCycle.setoid τ') b = cls (SameCycle.setoid τ) b := by
    ext z
    rw [mem_cls, mem_cls]
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := (hz : τ'.SameCycle b z).exists_nat_pow_eq
      exact ⟨k, by simpa only [zpow_natCast, ← (iter b hb k).2] using hk⟩
    · intro hz
      obtain ⟨k, hk⟩ := (hz : τ.SameCycle b z).exists_nat_pow_eq
      exact ⟨k, by simpa only [zpow_natCast, (iter b hb k).2] using hk⟩
  have inner (f : Perm α) (g : Perm β) (hg : ∀ a, g (e a) = e (f a)) :
      ∑ b ∈ U, oddWeight (cls (SameCycle.setoid g) b).card = oddMass (SameCycle.setoid f) := by
    simp only [U, Finset.sum_map, cls_map_invariant e hg, Finset.card_map, oddMass]
  have extSum : ∑ b ∈ Uᶜ, oddWeight (cls (SameCycle.setoid τ') b).card =
      ∑ b ∈ Uᶜ, oddWeight (cls (SameCycle.setoid τ) b).card := by
    exact Finset.sum_congr rfl fun b hb => by rw [co b (Finset.mem_compl.1 hb)]
  change (∑ b, oddWeight (cls (SameCycle.setoid τ') b).card) + _ = (∑ b,
      oddWeight (cls (SameCycle.setoid τ) b).card) + _
  rw [← Finset.sum_add_sum_compl U, ← Finset.sum_add_sum_compl U (fun b =>
      oddWeight (cls (SameCycle.setoid τ) b).card), inner _ _ h', inner _ _ h, extSum]
  ac_rfl

end

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- A label’s index after the cut is its transported old index. -/
theorem idxOf_after_cut {w : List ℕ} (hn : w.Nodup) {i j k t : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k ≤ w.length) (ht : t ∈ w) :
    (transposition w i j k).idxOf t = shiftPosInv i j k (w.idxOf t) := by
  let v := shiftPosInv i j k (w.idxOf t)
  have hr := List.idxOf_lt_length_iff.2 ht
  have hlen := length_transposition hij.le hjk.le hk
  have hv : v < (transposition w i j k).length := by
    rw [hlen]; unfold v shiftPosInv; split_ifs <;> omega
  have inv : shiftPos i j k v = w.idxOf t := by unfold v shiftPos shiftPosInv; split_ifs <;> omega
  have ent : (transposition w i j k)[v] = t := by
    rw [getElem_transposition hij.le hjk.le hk]
    simpa only [inv] using List.getElem_idxOf hr
  have hd := (perm_transposition (l := w) hij.le hjk.le).nodup_iff.2 hn
  simpa only [ent] using hd.idxOf_getElem v hv

-- Segment order after the exchange: before, second block, first block, after.
private def band (a b c x : ℕ) : ℕ :=
  if x < a then 0 else if x < b then 2 else if x < c then 1 else 3

private theorem shift_inv_lt {a b c i j : ℕ} (hab : a < b) (hbc : b < c) :
    shiftPosInv a b c i < shiftPosInv a b c j ↔
      band a b c i < band a b c j ∨ (band a b c i = band a b c j ∧ i < j) := by
  unfold shiftPosInv band
  split_ifs <;> omega

/-- Transporting cuts preserves agreement of relative orders, regardless of gaps between marked
points. -/
theorem shift_order_transport {A B C I J a b c i j : ℕ} (hab : a < b) (hbc : b < c)
    (hAB : A < B) (hBC : B < C)
    (ia : I < A ↔ i < a) (ib : I < B ↔ i < b) (ic : I < C ↔ i < c)
    (ja : J < A ↔ j < a) (jb : J < B ↔ j < b) (jc : J < C ↔ j < c) (ij : I < J ↔ i < j) :
    shiftPosInv A B C I < shiftPosInv A B C J ↔ shiftPosInv a b c i < shiftPosInv a b c j := by
  rw [shift_inv_lt hAB hBC, shift_inv_lt hab hbc]
  simp only [band, ia, ib, ic, ja, jb, jc, ij]

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
