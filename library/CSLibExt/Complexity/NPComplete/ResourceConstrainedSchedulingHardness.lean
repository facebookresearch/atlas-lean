/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to RESOURCE CONSTRAINED SCHEDULING

Go through PARTITION. For a positive total `b`, use the doubled entries as requirements of
one resource of bound `b`, with enough processors to run all tasks and a deadline of two.
The two slots together require `2 * b`, so both loads must be exactly `b`. Selecting the
occurrences in the first slot therefore gives a partition, even when entries repeat.

`Partition.reduceToSubsetSum` already computes the total and doubles the entries on binary
strings. A further scan wraps each doubled entry in a singleton row. It treats the zero total
and the malformed-input sentinel separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- A sublist selects occurrences, not distinct values. Put the selected indices in slot zero.
private theorem sublist_iff_slot {n : ℕ} (w : Fin n → ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist (List.ofFn w) ∧ s.sum = b) ↔
      ∃ σ : Fin n → ℕ, (∀ t, σ t + 1 ≤ 2) ∧ (∑ t, if σ t = 0 then w t else 0) = b := by
  induction n generalizing b with
  | zero =>
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' : s = [] := by simpa using hs
      exact ⟨Fin.elim0, fun t => t.elim0, by simp [hs']⟩
    · rintro ⟨σ, -, rfl⟩
      exact ⟨[], List.nil_sublist _, by simp⟩
  | succ n ih =>
    rw [List.ofFn_succ]
    specialize ih (fun i => w i.succ)
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
      · obtain ⟨σ, hσ, h⟩ := (ih _).mp ⟨s, hs, rfl⟩
        refine ⟨Fin.cons 1 σ, ?_, ?_⟩
        · intro t
          cases t using Fin.cases <;> simp [hσ]
        · rw [Fin.sum_univ_succ]
          simpa using h
      · obtain ⟨σ, hσ, h⟩ := (ih _).mp ⟨r, hr, rfl⟩
        refine ⟨Fin.cons 0 σ, ?_, ?_⟩
        · intro t
          cases t using Fin.cases <;> simp [hσ]
        · rw [Fin.sum_univ_succ]
          simp [h]
    · rintro ⟨σ, hσ, rfl⟩
      rw [Fin.sum_univ_succ]
      obtain ⟨s, hs, he⟩ := (ih _).mpr ⟨fun t => σ t.succ, fun t => hσ _, rfl⟩
      by_cases h : σ 0 = 0
      · exact ⟨w 0 :: s, hs.cons_cons _, by simp [h, he]⟩
      · exact ⟨s, hs.cons _, by simp [h, he]⟩

private def twoSlots (ws : List ℕ) (b m : ℕ) : ResourceConstrainedSchedulingInstance :=
  (m, 1, [b], ws.map (fun a => [a]), 2)

private theorem twoSlots_correct (ws : List ℕ) (b m : ℕ) (hb : 0 < b) (hm : ws.length < m)
    (htotal : ws.sum = b * 2) :
    resourceConstrainedSchedulingDec (bitEncode (twoSlots ws b m)) = true ↔
      ∃ s : List ℕ, s.Sublist ws ∧ s.sum = b := by
  classical
  let i := twoSlots ws b m
  let w := fun t : Task i => req i t 0
  have hw : List.ofFn w = ws := by
    have hget : w = (fun row : List ℕ => row.getD 0 0) ∘ i.2.2.2.1.get := by
      funext t
      simp only [w, req, List.getD_eq_getElem _ _ t.isLt, Function.comp_apply,
        List.get_eq_getElem]
    rw [hget, ← List.map_ofFn, List.ofFn_get]
    simp [i, twoSlots, List.map_map, Function.comp_def]
  have hsum : ∑ t, w t = b * 2 := by rw [← Fin.sum_ofFn, hw, htotal]
  have hrun (σ : Task i → ℕ) (u : ℕ) :
      ∑ t ∈ running i σ u, w t = ∑ t, if σ t = u then w t else 0 := by
    rw [running, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => if_congr (by omega) rfl rfl
  have both (σ : Task i → ℕ) (hd : ∀ t, σ t + 1 ≤ 2) :
      (∑ t ∈ running i σ 0, w t) + (∑ t ∈ running i σ 1, w t) = b * 2 := by
    rw [hrun, hrun, ← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro t _
    have : σ t = 0 ∨ σ t = 1 := by have := hd t; omega
    rcases this with h | h <;> simp [h]
  simp only [resourceConstrainedSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  change WellFormed i ∧ ResourceConstrainedSchedulingFeasible i ↔ _
  conv_rhs => rw [← hw, sublist_iff_slot]
  constructor
  · rintro ⟨-, σ, hd, -, hB⟩
    refine ⟨σ, hd, ?_⟩
    rw [← hrun]
    have h0 : ∑ t ∈ running i σ 0, w t ≤ b := hB 0 0 (by exact Nat.zero_lt_one)
    have h1 : ∑ t ∈ running i σ 1, w t ≤ b := hB 1 0 (by exact Nat.zero_lt_one)
    have := both σ hd
    omega
  · rintro ⟨σ, hd, h0⟩
    rw [← hrun] at h0
    have hload (u : ℕ) : ∑ t ∈ running i σ u, w t ≤ b := by
      match u with
      | 0 => exact h0.le
      | 1 => have := both σ hd; omega
      | u + 2 =>
        have hn (t : Task i) : σ t ≠ u + 2 := by have := hd t; omega
        simp [hrun, hn]
    have hsize : i.2.2.2.1.length < m := by simpa [i, twoSlots] using hm
    refine ⟨⟨Nat.zero_lt_of_lt hsize, Nat.zero_lt_one, rfl, ?_, ?_, by exact Nat.zero_lt_succ 1⟩,
      σ, hd, ?_, ?_⟩
    · simp [i, twoSlots, hb]
    · intro row hr
      have hlen : row.length = 1 := by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
        rfl
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨hlen, fun k hk => ?_⟩
      change k < 1 at hk
      obtain rfl : k = 0 := by omega
      have ht : t ∈ running i σ (σ t) := by simp [running]
      have ht' : w t ≤ b := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
        (hload (σ t))
      change (i.2.2.2.1.get t).getD 0 0 ≤ b
      simpa only [w, req, List.getD_eq_getElem _ _ t.isLt, List.get_eq_getElem] using ht'
    · intro u
      exact (Finset.card_le_univ _).trans (by simpa [Task, i, twoSlots] using hm.le)
    · intro u k hk
      change k < 1 at hk
      obtain rfl : k = 0 := by omega
      exact hload u

-- Each input frame becomes a frame containing a single frame: double the delimiters.
private def singletonRows : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private theorem singletonRows_eq (ws : List ℕ) :
    singletonRows (ws.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (ws.map fun a => [a]) := by
  have doubleFrame (p : List Bool) :
      p.flatMap (fun b => [true, true, true, b]) ++ [true, false, false] =
        delimit (delimit p) := by
    induction p with
    | nil => rfl
    | cons b p ih => simp [delimit, ih]
  induction ws with
  | nil => exact blocks_nil _ _ _
  | cons a ws ih =>
    rw [List.flatMap_cons, singletonRows, blocks_frame, List.nil_append, doubleFrame]
    change _ ++ singletonRows _ = delimit (bitEncode [a]) ++ bitEncode (ws.map fun a => [a])
    rw [ih]
    change _ = delimit (delimit (encodeNat a) ++ []) ++ _
    rw [List.append_nil]

-- A nonempty, canonical processor count with more bits than there are tasks. No need to
-- count the rows or to enumerate processors: only the binary encoding goes into the output.
private def convertSlots (x : List Bool) : List Bool :=
  let b := firstFrame x
  let r := afterFrame x
  if b.isEmpty then bitEncode (twoSlots [] 1 1)
  else if r.isEmpty then []
  else delimit (r ++ [true]) ++ (delimit (encodeNat 1) ++
    (delimit (delimit b) ++ (delimit (singletonRows r) ++ encodeNat 2)))

private theorem polyConvertSlots : IsPolyTime convertSlots :=
  polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst _)
      (polyPack (polyAppend polyAfterFrame (polyConst [true]))
        (polyPack (polyConst (encodeNat 1)) (polyPack (polyFirstFrame.comp polyDelimit)
          (polyPack (polyAfterFrame.comp (polyBlocks [] (fun b => [true, true, true, b])
            (fun _ => [true, false, false]))) (polyConst (encodeNat 2)))))))

private theorem convertSlots_pos (ws : List ℕ) (b : ℕ) (hb : 0 < b) (ht : ws.sum = b * 2) :
    resourceConstrainedSchedulingDec (convertSlots (encodeSS ws b)) = true ↔
      ∃ s : List ℕ, s.Sublist ws ∧ s.sum = b := by
  let r := ws.flatMap fun a => delimit (encodeNat a)
  let m := decodeNat (r ++ [true])
  have hm : encodeNat m = r ++ [true] :=
    (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (Or.inr (by simp))
  have hlen : ws.length ≤ r.length := SSVerify.length_le_flatMap ws
  have hm' := EmitSS.encodeNat_length_le m
  rw [hm, List.length_append, List.length_singleton] at hm'
  have hr : r.isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    rw [he, List.length_nil] at hlen
    have : ws = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at ht
    omega
  have hp : (encodeNat b).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have := (decodeNat_eq_zero_iff _).mpr he
    rw [decode_encodeNat] at this
    omega
  rw [← twoSlots_correct ws b m hb (by omega) ht]
  have hout : convertSlots (encodeSS ws b) = bitEncode (twoSlots ws b m) := by
    have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (c : β) :
        bitEncode (a, c) = delimit (bitEncode a) ++ bitEncode c := rfl
    simp only [twoSlots, pair, BinaryNatEncoding.bitEncode_nat, encodeSS, show
      ws.flatMap (fun a => delimit (encodeNat a)) = r from rfl]
    rw [show bitEncode [b] = delimit (encodeNat b) ++ [] from rfl]
    simp only [convertSlots, firstFrame_delimit, afterFrame_delimit, hp, hr, Bool.false_eq_true,
      ↓reduceIte, hm, List.append_nil]
    rw [show singletonRows r = _ from singletonRows_eq ws]
  rw [hout]

private theorem convertSlots_correct (x : List Bool) :
    Partition.partitionDec x =
      resourceConstrainedSchedulingDec (convertSlots (Partition.reduceToSubsetSum x)) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hbad : convertSlots noSS = [] := rfl
    have hnil : bitDecode (α := ResourceConstrainedSchedulingInstance) [] = none := rfl
    simp only [Partition.partitionDec, Partition.reduceToSubsetSum, hx, hbad,
      resourceConstrainedSchedulingDec, hnil]
  | some as =>
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, Partition.reduceToSubsetSum, hx, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos as.sum with h | h
    · have he : Partition.PartitionFeasible as := ⟨[], List.nil_sublist _, by simp [h]⟩
      have hz : convertSlots (encodeSS (as.map (· * 2)) as.sum) = bitEncode (twoSlots [] 1 1) := by
        simp [convertSlots, encodeSS, h, TM2Recursive.encodeNat_zero]
      rw [hz, iff_true_intro he, true_iff]
      simp only [resourceConstrainedSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
      have empty (u : ℕ) : running (twoSlots [] 1 1) (fun _ => 0) u = ∅ :=
        Finset.eq_empty_of_forall_notMem fun t => Fin.elim0 t
      refine ⟨by simp [WellFormed, twoSlots], fun _ => 0, fun t => Fin.elim0 t, ?_, ?_⟩
      · intro u
        simp [empty]
      · intro u k _
        simp [empty]
    · rw [convertSlots_pos _ _ h (by simpa using List.sum_map_mul_right as id 2)]
      exact Partition.feasible_iff_doubled_sublist as

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS10]; Garey and Johnson (1975).
-/
public theorem satDec_polyManyOneRed_resourceConstrainedScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec resourceConstrainedSchedulingDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨convertSlots ∘ Partition.reduceToSubsetSum,
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyConvertSlots,
      convertSlots_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
