/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting unit-distance edges in a set family

Two sets at Hamming distance one determine the differing coordinate and the lower endpoint.
Compressing a set family downward never decreases the number of such edges in any direction.
-/

namespace MathlibExt.Combinatorics.UnitDistance

open Finset
open scoped FinsetFamily

variable {V : Type*} [DecidableEq V]

/-- Lower endpoints of the unit-distance edges in the given coordinate of a finite set family. -/
@[expose] public def bases (b : V) (F : Finset (Finset V)) : Finset (Finset V) :=
  F.nonMemberSubfamily b ∩ F.memberSubfamily b

private theorem mem_bases {b : V} {s : Finset V} {F : Finset (Finset V)} :
    s ∈ bases b F ↔ b ∉ s ∧ s ∈ F ∧ insert b s ∈ F := by
  simp [bases]
  tauto

private theorem mem_compress_upper {a : V} {F : Finset (Finset V)} {s : Finset V} (ha : a ∈ s) :
    s ∈ 𝓓 a F ↔ s ∈ F ∧ s.erase a ∈ F := by simp [Down.mem_compression, insert_eq_of_mem ha]

private theorem mem_compress_lower {a : V} {F : Finset (Finset V)} {s : Finset V} (ha : a ∉ s) :
    s ∈ 𝓓 a F ↔ s ∈ F ∨ insert a s ∈ F := by
  simp only [Down.mem_compression, erase_eq_of_notMem ha, and_self]
  tauto

private theorem bases_compress_self (a : V) (F : Finset (Finset V)) :
    bases a (𝓓 a F) = bases a F := by
  ext s
  by_cases h : a ∈ s
  · simp [mem_bases, h]
  · simp only [mem_bases, h, not_false_eq_true, true_and, mem_compress_lower h,
      mem_compress_upper (mem_insert_self a s), erase_insert h]
    tauto

private theorem compress_bases_subset {a b : V} (hab : a ≠ b) (F : Finset (Finset V)) :
    𝓓 a (bases b F) ⊆ bases b (𝓓 a F) := by
  intro s h
  by_cases ha : a ∈ s
  · have ⟨hs, he⟩ := (mem_compress_upper ha).mp h
    obtain ⟨hb, hs, hi⟩ := mem_bases.mp hs
    obtain ⟨_, he, hei⟩ := mem_bases.mp he
    refine mem_bases.mpr ⟨hb, (mem_compress_upper ha).mpr ⟨hs, he⟩,
      (mem_compress_upper (mem_insert_of_mem ha)).mpr ⟨hi, ?_⟩⟩
    rwa [erase_insert_of_ne hab.symm]
  · rcases (mem_compress_lower ha).mp h with hs | hs
    · obtain ⟨hb, hs, hi⟩ := mem_bases.mp hs
      exact mem_bases.mpr ⟨hb, (mem_compress_lower ha).mpr (.inl hs),
        (mem_compress_lower (by simpa [hab] using ha)).mpr (.inl hi)⟩
    · obtain ⟨hb, hs, hi⟩ := mem_bases.mp hs
      refine mem_bases.mpr ⟨fun e => hb (mem_insert_of_mem e),
        (mem_compress_lower ha).mpr (.inr hs),
        (mem_compress_lower (by simpa [hab] using ha)).mpr (.inr ?_)⟩
      rwa [insert_comm]

/-- Down-compression does not decrease the number of unit-distance edges in any coordinate. -/
public theorem card_bases_le_compression (a b : V) (F : Finset (Finset V)) :
    (bases b F).card ≤ (bases b (𝓓 a F)).card := by
  by_cases h : a = b
  · simp [h, bases_compress_self]
  · simpa only [Down.card_compression] using card_le_card (compress_bases_subset h F)

private def EraseClosed (b : V) (F : Finset (Finset V)) : Prop :=
  ∀ s ∈ F, s.erase b ∈ F

private theorem closed_compress {a b : V} {F : Finset (Finset V)} (h : EraseClosed b F) :
    EraseClosed b (𝓓 a F) := by
  intro s hs
  by_cases hab : a = b
  · subst b
    exact Down.erase_mem_compression_of_mem_compression hs
  by_cases ha : a ∈ s
  · obtain ⟨hs, hsa⟩ := (mem_compress_upper ha).mp hs
    apply (mem_compress_upper (mem_erase.mpr ⟨hab, ha⟩)).mpr
    exact ⟨h _ hs, by rw [erase_right_comm]; exact h _ hsa⟩
  · apply (mem_compress_lower (fun e => ha (mem_of_mem_erase e))).mpr
    rcases (mem_compress_lower ha).mp hs with hs | hs
    · exact Or.inl (h _ hs)
    · exact Or.inr (by simpa [erase_insert_of_ne hab] using h _ hs)

private theorem exists_compressed (F : Finset (Finset V)) (u : Finset V) :
    ∃ D : Finset (Finset V), D.card = F.card ∧ D.vcDim ≤ F.vcDim ∧
      (∀ b, (bases b F).card ≤ (bases b D).card) ∧ ∀ b ∈ u, EraseClosed b D := by
  induction u using Finset.induction with
  | empty => exact ⟨F, rfl, le_rfl, fun _ => le_rfl, by simp⟩
  | insert a u _ ih =>
    obtain ⟨D, hcard, hdim, hbase, hclosed⟩ := ih
    refine ⟨𝓓 a D, (Down.card_compression ..).trans hcard, (vcDim_compress_le ..).trans hdim,
      fun b => (hbase b).trans (card_bases_le_compression a b D), ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact fun _ _ => Down.erase_mem_compression_of_mem_compression ‹_›
    · exact closed_compress (hclosed b hb)

private theorem lowerSet_of_closed {D : Finset (Finset V)} (h : ∀ a, EraseClosed a D) :
    IsLowerSet (D : Set (Finset V)) := by
  intro s t hts hs
  induction s using Finset.strongInductionOn generalizing t with | _ s ih =>
  by_cases he : t = s
  · simpa [he] using hs
  obtain ⟨b, hb, hbt⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hts he)
  exact ih (s.erase b) (erase_ssubset hb) (fun x hx => mem_erase.mpr ⟨fun e => hbt (e ▸ hx),
    hts hx⟩) (h b s hs)

/-- In a finite set family on a finite ground type, the number of unordered pairs differing in
exactly one coordinate is at most the VC-dimension times the size of the family. The sum counts
each edge at its unique differing coordinate. -/
public theorem sum_card_bases_le [Fintype V] (F : Finset (Finset V)) :
    ∑ b, (bases b F).card ≤ F.vcDim * F.card := by
  obtain ⟨D, hcard, hdim, hbase, hclosed⟩ := exists_compressed F univ
  have lower := lowerSet_of_closed (fun b => hclosed b (mem_univ _))
  have bound (s : Finset V) (hs : s ∈ D) : s.card ≤ D.vcDim :=
    (mem_shatterer.mp (subset_shatterer lower hs)).card_le_vcDim
  have col (b : V) : (bases b D).card ≤ (D.filter fun s => b ∈ s).card := by
    apply (card_le_card (inter_subset_right (s₁ := D.nonMemberSubfamily b)
      (s₂ := D.memberSubfamily b))).trans
    exact le_of_eq (card_image_of_injOn ((erase_injOn' b).mono (by simp)))
  calc
    _ ≤ ∑ b, (D.filter fun s => b ∈ s).card := sum_le_sum fun b _ => (hbase b).trans (col b)
    _ = ∑ s ∈ D, s.card := by
      simp_rw [card_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _s ∈ D, D.vcDim := sum_le_sum bound
    _ ≤ _ := by simpa [hcard, mul_comm] using Nat.mul_le_mul_left F.card hdim

end MathlibExt.Combinatorics.UnitDistance
