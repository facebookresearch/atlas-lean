/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i` belongs to NP

This module proves that the two-machine multipurpose unit-time job shop with release dates and
total weighted completion time belongs to NP
(`multiPurposeUnitJobShopReleaseWeightedCompletion_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

local notation "Inst" => MultiPurposeUnitJobShopReleaseWeightedCompletionInstance

-- Each entry is a machine and a start time. Read only the positions of actual operations;
-- a missing entry supplies machine zero, which cannot be eligible in a well-formed instance.
private abbrev Table := List (List (ℕ × ℕ))

private def slot (T : Table) (j k : ℕ) : ℕ × ℕ := (T.getD j []).getD k (0, 0)

private def completion (i : Inst) (T : Table) (j : ℕ) : ℕ :=
  (slot T j ((i.1.2.1.getD j []).length - 1)).2 + 1

private def allOps (i : Inst) (p : ℕ → ℕ → Bool) : Bool :=
  (List.range i.1.2.1.length).all fun j => (List.range (i.1.2.1.getD j []).length).all (p j)

private theorem allOps_iff (i : Inst) (p : ℕ → ℕ → Bool) :
    allOps i p = true ↔ ∀ j : Fin i.1.2.1.length, ∀ k : Fin (i.1.2.1.get j).length,
      p j k = true := by
  simp only [allOps, List.all_eq_true, List.mem_range, Fin.forall_iff]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [List.getD_eq_getElem _ _ hj]; rfl

-- With unit lengths and integer starts, a machine conflict is a repeated slot.
private def check (i : Inst) (T : Table) : Bool :=
  let jobs := i.1.2.1
  decide (i.1.1 = 2) && jobs.all (fun job => !job.isEmpty) &&
    jobs.all (fun job => job.all fun o => !o.2.isEmpty) &&
    jobs.all (fun job => job.all fun o => o.2.all fun m => decide (1 ≤ m ∧ m ≤ i.1.1)) &&
    jobs.all (fun job => job.all fun o => decide (o.1 = 1)) &&
    decide (i.2.length = jobs.length) &&
    allOps i (fun j k =>
      let job := jobs.getD j []
      let s := slot T j k
      decide (s.1 ∈ (job.getD k (0, [])).2) && decide ((i.2.getD j (0, 0)).1 ≤ s.2) &&
      (!decide (k + 1 < job.length) || decide (s.2 < (slot T j (k + 1)).2)) &&
      allOps i fun j' k' => !decide (s = slot T j' k') || decide (j = j' ∧ k = k')) &&
    decide (((List.range jobs.length).map fun j =>
      (i.2.getD j (0, 0)).2 * completion i T j).sum ≤ i.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : Inst × Table => check z.1 z.2) := by
  simp only [check, allOps, completion, slot]
  fun_prop

private theorem check_iff (i : Inst) (T : Table) :
    check i T = true ↔ WellFormed i ∧
      (∀ j : Fin i.1.2.1.length, ∀ k : Fin (i.1.2.1.get j).length,
        (slot T j k).1 ∈ ((i.1.2.1.get j).get k).2 ∧
        (i.2.getD j (0, 0)).1 ≤ (slot T j k).2 ∧
        (k.val + 1 < (i.1.2.1.get j).length → (slot T j k).2 < (slot T j (k.val + 1)).2) ∧
        ∀ j' : Fin i.1.2.1.length, ∀ k' : Fin (i.1.2.1.get j').length,
          slot T j k = slot T j' k' → j.val = j'.val ∧ k.val = k'.val) ∧
      ∑ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).2 * completion i T j ≤ i.1.2.2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, allOps_iff, List.getD_eq_get, Bool.or_eq_true,
    decide_eq_false_iff_not, ← imp_iff_not_or, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range, and_assoc]
  exact ⟨fun ⟨hm, hn, he, hl, hu, hp, rest⟩ => ⟨⟨⟨hm, hn, he, hl⟩, hu, hp⟩, rest⟩,
    fun ⟨⟨⟨hm, hn, he, hl⟩, hu, hp⟩, rest⟩ => ⟨hm, hn, he, hl, hu, hp, rest⟩⟩

private theorem sound (i : Inst) (T : Table) (h : check i T = true) :
    WellFormed i ∧ MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible i := by
  obtain ⟨hw, hop, hsum⟩ := (check_iff i T).mp h
  have hu (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :=
    hw.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)
  refine ⟨hw, fun t => (slot T t.1 t.2).1, fun t => (slot T t.1 t.2).2,
    ⟨fun t => (hop t.1 t.2).1, ?_, ?_⟩, fun t => (hop t.1 t.2).2.1,
    fun j => completion i T j, ?_, hsum⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne ha _ _
    have hne' : (slot T j k).2 ≠ (slot T j' k').2 := by
      intro he
      obtain ⟨hj, hk⟩ := (hop j k).2.2.2 j' k' (Prod.ext ha he)
      obtain rfl := Fin.ext hj
      exact hne (by rw [Fin.ext hk])
    change (slot T j k).2 + ((i.1.2.1.get j).get k).1 ≤ (slot T j' k').2 ∨
      (slot T j' k').2 + ((i.1.2.1.get j').get k').1 ≤ (slot T j k).2
    rw [hu, hu]
    omega
  · intro j k k' hk
    change (slot T j k).2 + ((i.1.2.1.get j).get k).1 ≤ (slot T j k').2
    rw [hu, hk]
    exact (hop j k).2.2.1 (hk ▸ k'.isLt)
  · intro j k hk
    change completion i T j = (slot T j k).2 + ((i.1.2.1.get j).get k).1
    rw [completion, List.getD_eq_get, show (i.1.2.1.get j).length - 1 = k.val by omega, hu]

/-! ### A short certificate -/

-- Unit-time compression: the start times above `R` among `S` are renumbered consecutively after
-- `R`.
private def compress (S : Finset ℕ) (R s : ℕ) : ℕ :=
  if s ≤ R then s else R + (S.filter fun u => R < u ∧ u ≤ s).card

private theorem compress_lt {S : Finset ℕ} {R s s' : ℕ} (hs' : s' ∈ S) (h : s < s') :
    compress S R s < compress S R s' := by
  unfold compress
  split_ifs with h₁ h₂ h₂
  · exact h
  · have := (Finset.card_pos (s := S.filter fun u => R < u ∧ u ≤ s')).mpr
      ⟨s', Finset.mem_filter.mpr ⟨hs', by omega, le_rfl⟩⟩
    omega
  · omega
  · have hsub : (S.filter fun u => R < u ∧ u ≤ s) ⊆ S.filter fun u => R < u ∧ u ≤ s' :=
      fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.1, hu.2.2.trans h.le⟩
    have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨s', Finset.mem_filter.mpr ⟨hs', by omega, le_rfl⟩, fun hm => by
        simp only [Finset.mem_filter] at hm
        omega⟩)
    omega

private theorem compress_le (S : Finset ℕ) (R s : ℕ) : compress S R s ≤ s := by
  unfold compress
  split_ifs with h
  · exact le_rfl
  · have := (Finset.card_le_card (s := S.filter fun u => R < u ∧ u ≤ s) (t := Finset.Ioc R s)
      fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hu ⊢
        exact hu.2).trans_eq (Nat.card_Ioc R s)
    omega

private theorem le_compress (S : Finset ℕ) {R r s : ℕ} (hR : r ≤ R) (hs : r ≤ s) :
    r ≤ compress S R s := by
  by_cases h : s ≤ R
  · rw [compress, ite_eq_left h]
    exact hs
  · rw [compress, ite_eq_right h]
    exact hR.trans (Nat.le_add_right _ _)

private theorem compress_le_add (S : Finset ℕ) (R s : ℕ) : compress S R s ≤ R + S.card := by
  unfold compress
  split_ifs with h
  · omega
  · have := Finset.card_filter_le S fun u => R < u ∧ u ≤ s
    omega

private theorem cert_length {X : ℕ} {T : Table} (hT : T.length ≤ X)
    (hrow : ∀ row ∈ T, row.length ≤ X ∧ ∀ e ∈ row, e.1 ≤ 2 ∧ e.2 < 2 ^ (X + 2)) :
    (bitEncode T).length ≤ 32 * (X + 1) ^ 3 := by
  have hTe : (bitEncode T).length ≤ T.length * (2 * (X * (2 * (X + 7) + 1)) + 1) := by
    refine PolyRaw.length_encode_list_le T _ fun row h => ?_
    refine (PolyRaw.length_encode_list_le row (X + 7) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (hrow row h).1)
    obtain ⟨h₁, h₂⟩ := (hrow row h).2 e he
    have := Nat.size_le.mpr (show e.1 < 2 ^ 2 by omega)
    have := Nat.size_le.mpr h₂
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  refine hTe.trans ((Nat.mul_le_mul_right _ hT).trans ?_)
  ring_nf
  omega

private theorem complete (i : Inst) (hw : WellFormed i)
    (hf : MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible i) :
    ∃ T : Table, check i T = true ∧ (bitEncode T).length ≤ 32 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨a, σ, hsched, hrel, C, hC, hsum⟩ := hf
  let X := (bitEncode i).length
  have hjobs : (bitEncode i.1.2.1).length ≤ X :=
    (PolyRaw.length_encode_fst_le i.1.2).trans
      ((PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i))
  have hn := (PolyRaw.length_le_encode_list _).trans hjobs
  have hN := (sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
    (bitDecode_bitEncode i.1.2.1)).trans hjobs
  -- Every release date is at most 2^X, so compressing later starts respects release dates.
  have hR (j : Fin i.1.2.1.length) : (i.2.getD j (0, 0)).1 ≤ 2 ^ X := by
    have hj : j.val < i.2.length := hw.2.2.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    have h := (PolyRaw.length_encode_fst_le i.2[j.val]).trans
      ((PolyRaw.length_encode_mem_le (List.getElem_mem hj)).trans (PolyRaw.length_encode_snd_le i))
    rw [BinaryNatEncoding.length_bitEncode] at h
    exact (Nat.size_le.mp h).le
  let S := Finset.univ.image σ
  have hcard : S.card ≤ X := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_sigma]
    simpa using hN
  have hS (t) : σ t ∈ S := Finset.mem_image_of_mem σ (Finset.mem_univ t)
  have hu (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :=
    hw.2.1 _ (List.get_mem _ j) _ (List.get_mem _ k)
  let T : Table := List.ofFn fun j => List.ofFn fun k => (a ⟨j, k⟩, compress S (2 ^ X) (σ ⟨j, k⟩))
  have hslot (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
      slot T j k = (a ⟨j, k⟩, compress S (2 ^ X) (σ ⟨j, k⟩)) := by
    simp [slot, T, List.getD_eq_getElem?_getD]
  refine ⟨T, (check_iff i T).mpr ⟨hw, ?_, ?_⟩, ?_⟩
  · intro j k
    rw [hslot]
    refine ⟨hsched.1 ⟨j, k⟩, le_compress _ (hR j) (hrel ⟨j, k⟩), ?_, ?_⟩
    · intro hk
      let k' : Fin (i.1.2.1.get j).length := ⟨k.val + 1, hk⟩
      have h : σ ⟨j, k⟩ + ((i.1.2.1.get j).get k).1 ≤ σ ⟨j, k'⟩ := hsched.2.2 j k k' rfl
      rw [hu] at h
      rw [show k.val + 1 = k'.val from rfl, hslot]
      exact compress_lt (hS _) h
    · intro j' k' he
      rw [hslot, Prod.mk.injEq] at he
      by_cases heq : (⟨j, k⟩ : (j : Fin i.1.2.1.length) × Fin (i.1.2.1.get j).length) = ⟨j', k'⟩
      · cases heq
        exact ⟨rfl, rfl⟩
      have hp₁ : 0 < ((i.1.2.1.get j).get k).1 := by rw [hu]; decide
      have hp₂ : 0 < ((i.1.2.1.get j').get k').1 := by rw [hu]; decide
      rcases hsched.2.1 _ _ heq he.1 hp₁ hp₂ with h | h
      · exact absurd he.2 (compress_lt (hS _) (lt_of_lt_of_le (Nat.lt_add_of_pos_right hp₁) h)).ne
      · exact absurd he.2 (compress_lt (hS _) (lt_of_lt_of_le (Nat.lt_add_of_pos_right hp₂) h)).ne'
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) hsum
    have hne := List.length_pos_iff_ne_nil.mpr (hw.1.2.1 _ (List.get_mem _ j))
    let k : Fin (i.1.2.1.get j).length := ⟨_, Nat.sub_lt hne Nat.one_pos⟩
    have hc : C j = σ ⟨j, k⟩ + ((i.1.2.1.get j).get k).1 := hC j k (by simp only [k]; omega)
    rw [hc, hu, completion, List.getD_eq_get, show (i.1.2.1.get j).length - 1 = k.val from rfl,
      hslot]
    exact Nat.add_le_add_right (compress_le _ _ _) _
  · refine cert_length (by simpa [T] using hn) fun row h => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    refine ⟨?_, fun e he => ?_⟩
    · rw [List.length_ofFn]
      exact (List.le_sum_of_mem
        (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))).trans hN
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      have hm := hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (hsched.1 ⟨j, k⟩)
      refine ⟨hm.2.trans_eq hw.1.1, ?_⟩
      change compress S (2 ^ X) (σ ⟨j, k⟩) < 2 ^ (X + 2)
      have := Nat.lt_two_pow_self (n := X)
      have := compress_le_add S (2 ^ X) (σ ⟨j, k⟩)
      rw [pow_add]
      omega

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeUnitJobShopReleaseWeightedCompletion_mem_NP :
    multiPurposeUnitJobShopReleaseWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  have cOp := polyCanonical_prod cn (polyCanonical_list cn)
  have dOp := polyDecodable_prod dn (polyDecodable_list dn)
  have ci : PolyCanonical Inst := polyCanonical_prod (polyCanonical_prod cn
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list cOp)) cn)) cp
  have di : PolyDecodable Inst := polyDecodable_prod (polyDecodable_prod dn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list dOp)) dn)) dp
  refine mem_NP_of_polyRaw ci di (polyCanonical_list cp) (polyDecodable_list dp)
    (P := fun i => WellFormed i ∧ MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible i)
    ?_ polyCheck sound (Polynomial.C 32 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;>
      simp [multiPurposeUnitJobShopReleaseWeightedCompletionDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using complete i hw hf

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion
