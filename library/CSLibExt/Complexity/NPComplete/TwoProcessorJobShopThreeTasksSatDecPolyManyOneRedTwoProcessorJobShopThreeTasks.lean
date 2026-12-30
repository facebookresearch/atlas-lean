/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to two-processor job-shop scheduling with at most three tasks per job

This module proves `satDec_polyManyOneRed_twoProcessorJobShopThreeTasks`.
A three-task separator leaves two equal windows on processor one. Balanced item jobs
fill these windows, and binary framing preserves polynomial time on every input string.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks

section Helpers

open JobShopScheduling

/-- The three-task separator and one processor-one job per item, with deadline `3 * b`. -/
private def gadget (as : List ℕ) (b : ℕ) : JobShopSchedulingInstance :=
  (2, [(b, 2), (b, 1), (b, 2)] :: as.map (fun a => [(a, 1)]), 3 * b)

private theorem gadget_wellFormed (as : List ℕ) {b : ℕ} (hb : 0 < b) :
    WellFormed (gadget as b) := by
  suffices h : ∀ (a p : ℕ),
      (a = b ∧ p = 2) ∨ (a = b ∧ p = 1) ∨ (a = b ∧ p = 2) → 1 ≤ p ∧ p ≤ 2 by
    simpa [WellFormed, JobShopScheduling.WellFormed, gadget, List.isChain_cons_cons, hb] using h
  rintro a p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

private def separator (as : List ℕ) (b : ℕ) (k : Fin 3) : Task (gadget as b) :=
  ⟨⟨0, by simp [gadget]⟩, k⟩

private theorem separator_length (as : List ℕ) (b : ℕ) (k : Fin 3) :
    taskLength (gadget as b) (separator as b k) = b := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> rfl

private theorem separator_processor (as : List ℕ) (b : ℕ) (k : Fin 3) :
    taskProcessor (gadget as b) (separator as b k) = if k.val = 1 then 1 else 2 := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> rfl

private def item (as : List ℕ) (b : ℕ) (j : Fin as.length) : Task (gadget as b) :=
  ⟨⟨j.val + 1, by simp [gadget]⟩,
    ⟨0, by simp [gadget, List.get_eq_getElem]⟩⟩

private theorem item_length (as : List ℕ) (b : ℕ) (j : Fin as.length) :
    taskLength (gadget as b) (item as b j) = as.get j := by
  simp [taskLength, item, gadget, List.get_eq_getElem]

private theorem item_processor (as : List ℕ) (b : ℕ) (j : Fin as.length) :
    taskProcessor (gadget as b) (item as b j) = 1 := by
  simp [taskProcessor, item, gadget, List.get_eq_getElem]

private theorem separator_forced (as : List ℕ) (b : ℕ)
    (σ : Task (gadget as b) → ℕ)
    (hchain : ∀ j (k k' : Fin ((gadget as b).2.1.get j).length), k'.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength (gadget as b) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hdeadline : ∀ j (k : Fin ((gadget as b).2.1.get j).length),
      k.val + 1 = ((gadget as b).2.1.get j).length →
        σ ⟨j, k⟩ + taskLength (gadget as b) ⟨j, k⟩ ≤ (gadget as b).2.2) :
    σ (separator as b 0) = 0 ∧ σ (separator as b 1) = b ∧
      σ (separator as b 2) = 2 * b := by
  have h01 := hchain (separator as b 0).1 (separator as b 0).2 (separator as b 1).2 rfl
  have h12 := hchain (separator as b 1).1 (separator as b 1).2 (separator as b 2).2 rfl
  have h2 := hdeadline (separator as b 2).1 (separator as b 2).2 rfl
  change σ (separator as b 0) + b ≤ σ (separator as b 1) at h01
  change σ (separator as b 1) + b ≤ σ (separator as b 2) at h12
  change σ (separator as b 2) + b ≤ 3 * b at h2
  omega

private theorem gadget_backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : JobShopSchedulingFeasible (gadget as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨σ, hinj, hmachine, hchain, hdeadline⟩ := h
  have hb := separator_forced as b σ hchain hdeadline
  let t (j : ℕ) := if hj : j < as.length then σ (item as b ⟨j, hj⟩) else 0
  have ht (j : ℕ) (hj : j < as.length) : t j = σ (item as b ⟨j, hj⟩) := by
    simp [t, hj]
  have ha (j : ℕ) (hj : j < as.length) :
      as.getD j 0 = taskLength (gadget as b) (item as b ⟨j, hj⟩) := by
    rw [item_length]
    simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, hj]
  refine FlowShop.sublist_of_two_windows (r := 2 * b) hsum t ?_ ?_ ?_
  · intro j hj
    let it := item as b ⟨j, hj⟩
    have hp : taskProcessor (gadget as b) it =
        taskProcessor (gadget as b) (separator as b 1) := item_processor as b ⟨j, hj⟩
    have hne : it ≠ separator as b 1 := by
      intro he
      have hv := congrArg (fun t => t.1.val) he
      change j + 1 = 0 at hv
      omega
    have hneq : σ it ≠ σ (separator as b 1) := fun he => hne (hinj _ _ hp he)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hs := hmachine (separator as b 1) it hp.symm hlt
      rw [hb.2.1] at hs
      left
      rw [ht j hj, ha j hj]
      exact hs
    · have hs := hmachine it (separator as b 1) hp hgt
      rw [hb.2.1, separator_length] at hs
      right
      rw [ht j hj]
      dsimp [it] at hs
      omega
  · intro j hj
    have hd := hdeadline (item as b ⟨j, hj⟩).1 (item as b ⟨j, hj⟩).2 (by
      simp [item, gadget, List.get_eq_getElem])
    rw [ht j hj, ha j hj, show 2 * b + b = 3 * b by omega]
    exact hd
  · intro j hj k hk hjk
    have hp : taskProcessor (gadget as b) (item as b ⟨j, hj⟩) =
        taskProcessor (gadget as b) (item as b ⟨k, hk⟩) := by
      rw [item_processor, item_processor]
    have hneq : σ (item as b ⟨j, hj⟩) ≠ σ (item as b ⟨k, hk⟩) := by
      intro he
      have hv := congrArg (fun t => t.1.val) (hinj _ _ hp he)
      change j + 1 = k + 1 at hv
      omega
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hs := hmachine (item as b ⟨k, hk⟩) (item as b ⟨j, hj⟩) hp.symm hlt
      left
      rw [ht j hj, ha j hj, ht k hk]
      exact hs
    · have hs := hmachine (item as b ⟨j, hj⟩) (item as b ⟨k, hk⟩) hp hgt
      right
      rw [ht k hk, ha k hk, ht j hj]
      exact hs

private theorem task_cases (as : List ℕ) (b : ℕ) (t : Task (gadget as b)) :
    (∃ k : Fin 3, t = separator as b k) ∨
      ∃ j : Fin as.length, t = item as b j := by
  rcases t with ⟨⟨j, hj⟩, k⟩
  cases j with
  | zero => exact Or.inl ⟨k, rfl⟩
  | succ j =>
    have hj' : j < as.length := by simpa [gadget] using hj
    have hk : k = ⟨0, by simp [gadget, List.get_eq_getElem]⟩ := by
      apply Fin.ext
      have h := k.isLt
      simp [gadget, List.get_eq_getElem] at h
      omega
    subst k
    exact Or.inr ⟨⟨j, hj'⟩, rfl⟩

private theorem gadget_forward {as : List ℕ} {b : ℕ} (hb : 0 < b)
    (hpos : ∀ a ∈ as, 0 < a) (hsum : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    JobShopSchedulingFeasible (gadget as b) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨times, _, hwin, hpair⟩ :=
    FlowShop.placeSublist hs (l := 0) (r := 2 * b) (b := b) (d := 3 * b)
      (by omega) (by omega) (by omega)
  let σ (t : Task (gadget as b)) :=
    if t.1.val = 0 then b * t.2.val else times.getD (t.1.val - 1) 0
  have hsσ (k : Fin 3) : σ (separator as b k) = b * k.val := by
    simp [σ, separator]
  have hiσ (j : Fin as.length) : σ (item as b j) = times.getD j.val 0 := by
    simp [σ, item]
  have ha (j : Fin as.length) : taskLength (gadget as b) (item as b j) = as.getD j.val 0 := by
    rw [item_length]
    simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, j.isLt]
  have hap (j : Fin as.length) : 0 < as.getD j.val 0 := by
    rw [← ha, item_length]
    exact hpos _ (List.get_mem as j)
  have hsep (j k : Fin as.length) (hjk : j ≠ k) :
      times.getD j.val 0 + as.getD j.val 0 ≤ times.getD k.val 0 ∨
        times.getD k.val 0 + as.getD k.val 0 ≤ times.getD j.val 0 := by
    have hv : j.val ≠ k.val := fun he => hjk (Fin.ext he)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact hpair j.val j.isLt k.val k.isLt hlt
    · exact (hpair k.val k.isLt j.val j.isLt hgt).symm
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro t t' hp he
    rcases task_cases as b t with ⟨k, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases task_cases as b t' with ⟨k', rfl⟩ | ⟨j', rfl⟩
    · rw [hsσ, hsσ] at he
      have hk : k = k' := Fin.ext (by nlinarith)
      rw [hk]
    · rw [separator_processor, item_processor] at hp
      have hk : k.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hsσ, hiσ, hk, Nat.mul_one] at he
      have hw := hwin j'.val j'.isLt
      have hpositive := hap j'
      rcases hw with hw | hw <;> omega
    · rw [item_processor, separator_processor] at hp
      have hk : k'.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hiσ, hsσ, hk, Nat.mul_one] at he
      have hw := hwin j.val j.isLt
      have hpositive := hap j
      rcases hw with hw | hw <;> omega
    · by_cases hjj : j = j'
      · rw [hjj]
      · have hh := hsep j j' hjj
        rw [hiσ, hiσ] at he
        have hpositive := hap j
        have hpositive' := hap j'
        rcases hh with hh | hh <;> omega
  · intro t t' hp hlt
    rcases task_cases as b t with ⟨k, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases task_cases as b t' with ⟨k', rfl⟩ | ⟨j', rfl⟩
    · rw [hsσ, hsσ, separator_length]
      rw [hsσ, hsσ] at hlt
      rcases k with ⟨k, hk⟩
      rcases k' with ⟨k', hk'⟩
      interval_cases k <;> interval_cases k' <;>
        simp only [Nat.mul_zero, Nat.mul_succ] at hlt ⊢ <;> omega
    · rw [separator_processor, item_processor] at hp
      have hk : k.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hsσ, hiσ, ha, hk, Nat.mul_one]
      rw [hiσ, hsσ, hk, Nat.mul_one] at hlt
      rcases hwin j'.val j'.isLt with hw | hw <;> omega
    · rw [item_processor, separator_processor] at hp
      have hk : k'.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hiσ, hsσ, separator_length, hk, Nat.mul_one]
      rw [hsσ, hiσ, hk, Nat.mul_one] at hlt
      have hpositive := hap j
      rcases hwin j.val j.isLt with hw | hw <;> omega
    · rw [hiσ, hiσ, ha]
      rw [hiσ, hiσ] at hlt
      have hjj : j' ≠ j := by rintro rfl; omega
      have hh := hsep j' j hjj
      rcases hh with hh | hh
      · exact hh
      · omega
  · intro j k k' hk
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by simp [gadget]⟩ := Fin.ext hj
      subst j
      change Fin 3 at k k'
      change σ (separator as b k) + taskLength (gadget as b) (separator as b k) ≤
        σ (separator as b k')
      rw [hsσ, hsσ, separator_length, hk, Nat.mul_add]
      omega
    · have hlen : ((gadget as b).2.1.get j).length = 1 := by
        rcases j with ⟨j, hj'⟩
        cases j with
        | zero => contradiction
        | succ j => simp [gadget, List.get_eq_getElem]
      have h₀ := k.isLt
      have h₁ := k'.isLt
      omega
  · intro j k hk
    rcases task_cases as b ⟨j, k⟩ with ⟨k', he⟩ | ⟨j', he⟩
    · have hlast : k'.val = 2 := by
        have h := congrArg (fun t => t.2.val + 1 = ((gadget as b).2.1.get t.1).length) he
        rw [h] at hk
        simpa [separator, gadget] using hk
      rw [he, hsσ, separator_length, hlast]
      simp [gadget]
      omega
    · rw [he, hiσ, ha]
      change times.getD j'.val 0 + as.getD j'.val 0 ≤ 3 * b
      rcases hwin j'.val j'.isLt with hw | hw <;> omega

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def positiveOnly (as : List ℕ) : List ℕ := as.filter (fun a => decide (0 < a))

private theorem positiveOnly_sum (as : List ℕ) : (positiveOnly as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [positiveOnly] at ih
    cases a <;> simp [positiveOnly, ih]

private theorem positiveOnly_pos (as : List ℕ) : ∀ a ∈ positiveOnly as, 0 < a := by
  simp [positiveOnly]

private theorem positiveOnly_sublist (as : List ℕ) : (positiveOnly as).Sublist as :=
  List.filter_sublist

private theorem positiveOnly_balanced (as : List ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist (positiveOnly as) ∧ s.sum = b) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans (positiveOnly_sublist as), he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨positiveOnly s, hs.filter _, (positiveOnly_sum s).trans he⟩

private theorem encode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem encode_list_cons {α : Type} [BitstringEncoding α] (a : α) (as : List α) :
    bitEncode (a :: as) = delimit (bitEncode a) ++ bitEncode as := rfl

private theorem encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_nat_list (as : List ℕ) :
    bitEncode as = as.flatMap (fun a => delimit (encodeNat a)) := by
  change ((as.map encodeNat).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

private def eraseZeros : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last.isNone then [] else [false])

private theorem eraseZeros_frame (p r : List Bool) :
    eraseZeros (delimit p ++ r) =
      (if p = [] then [] else delimit p) ++ eraseZeros r := by
  unfold eraseZeros
  rw [blocks_frame]
  have hw (xs : List Bool) : xs.flatMap (fun b => [true, b]) ++ [false] = delimit xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simpa [delimit] using congrArg (true :: b :: ·) ih
  cases p with
  | nil => rfl
  | cons b p =>
    have hn : (b :: p).getLast?.isNone = false := by simp
    simp only [List.nil_append, hn, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
    rw [hw]

private theorem eraseZeros_encode (as : List ℕ) :
    eraseZeros (bitEncode as) = bitEncode (positiveOnly as) := by
  induction as with
  | nil => simp [positiveOnly, eraseZeros, encode_list_nil]
  | cons a as ih =>
    change eraseZeros (delimit (encodeNat a) ++ bitEncode as) = _
    rw [eraseZeros_frame, ih]
    cases a with
    | zero =>
      have hz : encodeNat 0 = [] := rfl
      simp [positiveOnly, hz]
    | succ a =>
      have hne : encodeNat (a + 1) ≠ [] := by
        intro he
        have h := decode_encodeNat (a + 1)
        rw [he] at h
        change 0 = a + 1 at h
        omega
      simp only [positiveOnly, List.filter_cons, decide_eq_true_eq, Nat.zero_lt_succ,
        ↓reduceIte, hne, encode_list_cons, BinaryNatEncoding.bitEncode_nat]

private def widen (x : List Bool) : List Bool := x.flatMap (fun b => [true, b])
private def widen₂ (x : List Bool) : List Bool := widen (widen x)
private def widen₃ (x : List Bool) : List Bool := widen (widen₂ x)

private theorem widen_append (x y : List Bool) :
    widen (x ++ y) = widen x ++ widen y := List.flatMap_append

private theorem delimit_eq (x : List Bool) : delimit x = widen x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [delimit, widen, ih]

private def itemJobs : List Bool → List Bool :=
  blocks [] (fun b => widen₃ [b])
    (fun _ => widen₂ [false] ++ widen₂ (encodeNat 1) ++ widen [false] ++ [false])

private theorem itemJobs_frame (p r : List Bool) :
    itemJobs (delimit p ++ r) =
      delimit (delimit (delimit p ++ encodeNat 1)) ++ itemJobs r := by
  have happ (x y : List Bool) : widen₃ (x ++ y) = widen₃ x ++ widen₃ y := by
    simp only [widen₃, widen₂, widen_append]
  have hw : p.flatMap (fun b => widen₃ [b]) = widen₃ p := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      rw [List.flatMap_cons, ih]
      exact (happ [b] p).symm
  unfold itemJobs
  rw [blocks_frame, hw]
  simp only [List.nil_append, delimit_eq, widen_append, widen₂, widen₃, List.append_assoc]

private theorem itemJobs_encode (as : List ℕ) :
    itemJobs (bitEncode as) = bitEncode (as.map (fun a => [(a, 1)])) := by
  induction as with
  | nil => simp [itemJobs, encode_list_nil]
  | cons a as ih =>
    change itemJobs (delimit (encodeNat a) ++ bitEncode as) = _
    rw [itemJobs_frame, ih]
    simp only [List.map_cons, encode_list_cons, encode_list_nil, encode_pair,
      BinaryNatEncoding.bitEncode_nat, List.append_nil]

private def firstField := field true false
private def restField := field false true

private theorem firstField_encodeSS (as : List ℕ) (b : ℕ) :
    firstField (Cslib.Complexity.Karp.encodeSS as b) = encodeNat b := by
  simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]

private theorem restField_encodeSS (as : List ℕ) (b : ℕ) :
    restField (Cslib.Complexity.Karp.encodeSS as b) = bitEncode as := by
  simp [restField, Cslib.Complexity.Karp.encodeSS, field_delimit, encode_nat_list]

private def separatorRaw (x : List Bool) : List Bool :=
  let p := firstField x
  delimit (delimit (delimit p ++ encodeNat 2) ++
    delimit (delimit p ++ encodeNat 1) ++ delimit (delimit p ++ encodeNat 2))

private def deadlineRaw (x : List Bool) : List Bool :=
  let p := delimit (firstField x)
  firstField (Partition.reduceToSubsetSum (p ++ p ++ p))

private def assembled (x : List Bool) : List Bool :=
  delimit (encodeNat 2) ++
    delimit (separatorRaw x ++ itemJobs (eraseZeros (restField x))) ++ deadlineRaw x

private theorem assembled_encode (as : List ℕ) (b : ℕ) :
    assembled (Cslib.Complexity.Karp.encodeSS as b) =
      bitEncode (gadget (positiveOnly as) b) := by
  have hfirst : firstField (Cslib.Complexity.Karp.encodeSS as b) = encodeNat b := by
    simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]
  have hrest : restField (Cslib.Complexity.Karp.encodeSS as b) = bitEncode as := by
    simp [restField, Cslib.Complexity.Karp.encodeSS, field_delimit, encode_nat_list]
  have htriple : delimit (encodeNat b) ++ delimit (encodeNat b) ++ delimit (encodeNat b) =
      bitEncode ([b, b, b] : List ℕ) := by
    change _ = delimit (encodeNat b) ++ (delimit (encodeNat b) ++ (delimit (encodeNat b) ++ []))
    simp [List.append_assoc]
  have hdeadline : deadlineRaw (Cslib.Complexity.Karp.encodeSS as b) = encodeNat (3 * b) := by
    simp only [deadlineRaw, hfirst, htriple, Partition.reduceToSubsetSum, bitDecode_bitEncode]
    simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]
    congr 1
    omega
  rw [assembled, hrest, eraseZeros_encode, itemJobs_encode, hdeadline]
  simp only [separatorRaw, hfirst]
  simp only [gadget, encode_pair, encode_list_cons, encode_list_nil,
    BinaryNatEncoding.bitEncode_nat, List.append_nil, List.append_assoc]

private def yesInstance : JobShopSchedulingInstance := (2, [[(1, 2), (1, 1), (1, 2)]], 3)

private theorem yesInstance_accepted :
    twoProcessorJobShopThreeTasksDec (bitEncode yesInstance) = true := by
  have hw : WellFormed yesInstance := by
    unfold WellFormed JobShopScheduling.WellFormed yesInstance
    decide
  have hf : JobShopSchedulingFeasible yesInstance :=
    ⟨fun t => t.2.val, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorJobShopThreeTasksDec, hw, hf]

private def convert (x : List Bool) : List Bool :=
  if (eraseZeros (restField x)).isEmpty then
    if (firstField x).isEmpty then bitEncode yesInstance else []
  else assembled x

private def reducePartition (x : List Bool) : List Bool := convert (Partition.reduceToSubsetSum x)

private theorem reducePartition_correct (x : List Bool) :
    Partition.partitionDec x = twoProcessorJobShopThreeTasksDec (reducePartition x) := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [reducePartition, Partition.reduceToSubsetSum, hd]
    have he : convert Cslib.Complexity.Karp.noSS = [] := by
      simp only [convert, Cslib.Complexity.Karp.noSS, firstField_encodeSS,
        restField_encodeSS, encode_list_nil, eraseZeros, blocks_nil]
      rfl
    rw [he]
    simp [Partition.partitionDec, hd]
    rfl
  | some as =>
    simp only [reducePartition, Partition.reduceToSubsetSum, hd]
    have hfirst : firstField (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
        encodeNat as.sum := by
      simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]
    have hrest : restField (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
        bitEncode (as.map (· * 2)) := by
      simp [restField, Cslib.Complexity.Karp.encodeSS, field_delimit, encode_nat_list]
    have hsum : (positiveOnly (as.map (· * 2))).sum = 2 * as.sum := by
      rw [positiveOnly_sum]
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    by_cases hempty : positiveOnly (as.map (· * 2)) = []
    · have hz : as.sum = 0 := by rw [hempty] at hsum; simp at hsum; omega
      have he : convert (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
          bitEncode yesInstance := by
        unfold convert
        rw [hrest, eraseZeros_encode, hempty, hfirst, hz]
        rfl
      rw [he, yesInstance_accepted]
      simp only [Partition.partitionDec, hd, decide_eq_true_eq]
      exact ⟨[], List.nil_sublist _, by simp [hz]⟩
    · have hb : 0 < as.sum := by
        cases he : positiveOnly (as.map (· * 2)) with
        | nil => exact (hempty he).elim
        | cons a rest =>
          have hp := positiveOnly_pos (as.map (· * 2)) a (by rw [he]; simp)
          rw [he, List.sum_cons] at hsum
          omega
      have henc : (bitEncode (positiveOnly (as.map (· * 2)))).isEmpty = false := by
        cases he : positiveOnly (as.map (· * 2)) with
        | nil => exact (hempty he).elim
        | cons a rest =>
          change (delimit (encodeNat a) ++ bitEncode rest).isEmpty = false
          cases encodeNat a <;> rfl
      have he : convert (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
          bitEncode (gadget (positiveOnly (as.map (· * 2))) as.sum) := by
        simp only [convert, hrest, eraseZeros_encode, henc, Bool.false_eq_true,
          ↓reduceIte, assembled_encode]
      rw [he]
      have hw := gadget_wellFormed (positiveOnly (as.map (· * 2))) hb
      have hf : JobShopSchedulingFeasible (gadget (positiveOnly (as.map (· * 2))) as.sum) ↔
          Partition.PartitionFeasible as := by
        rw [Partition.feasible_iff_doubled_sublist, ← positiveOnly_balanced]
        exact ⟨gadget_backward hsum,
          gadget_forward hb (positiveOnly_pos _) hsum⟩
      simp [Partition.partitionDec, hd, twoProcessorJobShopThreeTasksDec, hw, hf]

private theorem polyConst (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have he : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => c) () =
      (fun _ : List Bool => c) := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  rw [← he]
  exact polyScan _ _ _

private theorem polyIsEmpty : IsPolyTime (fun x : List Bool => x.isEmpty) := by
  let step (_ : Bool) (_ : Bool) : Bool × List Bool := (false, [])
  have hf (x : List Bool) : scan step (fun q => [q]) false x = [false] := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step] using ih
  have he (x : List Bool) : scan step (fun q => [q]) true x = [x.isEmpty] := by
    cases x with
    | nil => rfl
    | cons b x => simpa [scan, step] using hf x
  have hp := (polyScan step (fun q => [q]) true).comp
    (isPolyTime_dup.comp (isPolyTime_heads fun a _ => a))
  simpa only [Function.comp_def, he, List.headD_cons] using hp

private theorem polyConvert : IsPolyTime convert := by
  have hfirst : IsPolyTime firstField := polyField true false
  have hrest : IsPolyTime restField := polyField false true
  have herase : IsPolyTime eraseZeros := polyBlocks _ _ _
  have hitems : IsPolyTime itemJobs := polyBlocks _ _ _
  have htask (p : ℕ) : IsPolyTime (fun x => delimit (delimit (firstField x) ++ encodeNat p)) :=
    (polyAppend (hfirst.comp polyDelimit) (polyConst (encodeNat p))).comp polyDelimit
  have hsep : IsPolyTime separatorRaw :=
    (polyAppend (polyAppend (htask 2) (htask 1)) (htask 2)).comp polyDelimit
  have htriple : IsPolyTime (fun x =>
      delimit (firstField x) ++ delimit (firstField x) ++ delimit (firstField x)) :=
    polyAppend (polyAppend (hfirst.comp polyDelimit) (hfirst.comp polyDelimit))
      (hfirst.comp polyDelimit)
  have hdeadline : IsPolyTime deadlineRaw :=
    (htriple.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hfirst
  have hassembled : IsPolyTime assembled :=
    polyAppend (polyAppend (polyConst (delimit (encodeNat 2)))
      ((polyAppend hsep ((hrest.comp herase).comp hitems)).comp polyDelimit)) hdeadline
  exact Cslib.Complexity.Karp.VetoManipulation.polyIte
    ((hrest.comp herase).comp polyIsEmpty)
    (Cslib.Complexity.Karp.VetoManipulation.polyIte (hfirst.comp polyIsEmpty)
      (polyConst (bitEncode yesInstance)) (polyConst [])) hassembled

private theorem polyReducePartition : IsPolyTime reducePartition :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyConvert

end Helpers

/-- **SAT reduces to JOB-SHOP SCHEDULING with two processors and at most three tasks per job.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18], comment; Gonzalez and
Sahni (1978). -/
public theorem satDec_polyManyOneRed_twoProcessorJobShopThreeTasks :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorJobShopThreeTasksDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reducePartition, polyReducePartition, reducePartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
