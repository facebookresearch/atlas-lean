/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# The single-robot unit flow shop with weighted late jobs belongs to NP

`robotFlowShopUnitWeightedLateJobs_mem_NP` uses a certificate of bounded start times,
transport end times, and the sum of the weights of the late jobs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

open RobotFlowShopUnitWeightedTardiness

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MinimumEquivalentDigraph (size_decodeNat_le)

private abbrev InstanceData := RobotFlowShopUnitWeightedTardinessInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Certificate := List Row × List ℕ × ℕ

/-- Count occupied slots strictly before a time. -/
private def compressedTime (occupied : Finset ℕ) (s : ℕ) : ℕ :=
  (occupied.filter (· < s)).card

private theorem compressedTime_le (occupied : Finset ℕ) (s : ℕ) :
    compressedTime occupied s ≤ s := by
  simpa [compressedTime] using Finset.card_le_card
    (show occupied.filter (· < s) ⊆ Finset.range s by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)

private theorem compressedTime_separates {occupied : Finset ℕ} {s d u : ℕ}
    (hslots : Finset.Ico s (s + d) ⊆ occupied) (h : s + d ≤ u) :
    compressedTime occupied s + d ≤ compressedTime occupied u := by
  let early := occupied.filter (· < s)
  let slots := Finset.Ico s (s + d)
  have hd : Disjoint early slots := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hl
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hl).1) (Finset.mem_filter.mp hk).2
  have hsub : early ∪ slots ⊆ occupied.filter (· < u) := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
    · exact Finset.mem_filter.mpr
        ⟨hslots hk, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 h⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact hc

private theorem boundedSchedule {i : InstanceData}
    (hf : RobotFlowShopUnitWeightedLateJobsFeasible i) :
    ∃ σ : Fin 2 → Job i → ℕ, ∃ ρ : Job i → ℕ,
      IsUnitRobotFlowShopSchedule (transportTime i) σ ρ ∧
      (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < σ 1 j + 1), weight i j) ≤ i.2 ∧
      (∀ m j, σ m j ≤ ∑ k, (transportTime i k + 2)) ∧
      (∀ j, ρ j ≤ ∑ k, (transportTime i k + 2)) := by
  obtain ⟨σ, ρ, hs, hcost⟩ := hf
  obtain ⟨⟨hmachines, _⟩, hprecedence, hrobot⟩ := hs
  let slots (j : Job i) :=
    (Finset.Ico (σ 0 j) (σ 0 j + 1) ∪ Finset.Ico (σ 1 j) (σ 1 j + 1)) ∪
      Finset.Ico (ρ j) (ρ j + transportTime i j)
  let occupied := Finset.univ.biUnion slots
  let time := compressedTime occupied
  have hcard : occupied.card ≤ ∑ j, (transportTime i j + 2) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro j _
    dsimp only [slots]
    have h := Finset.card_union_le
      (Finset.Ico (σ 0 j) (σ 0 j + 1) ∪ Finset.Ico (σ 1 j) (σ 1 j + 1))
      (Finset.Ico (ρ j) (ρ j + transportTime i j))
    have h' := Finset.card_union_le
      (Finset.Ico (σ 0 j) (σ 0 j + 1)) (Finset.Ico (σ 1 j) (σ 1 j + 1))
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at h h'
    omega
  have hmachineSlots (m : Fin 2) (j : Job i) :
      Finset.Ico (σ m j) (σ m j + 1) ⊆ occupied := by
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hk)
  have hrobotSlots (j : Job i) :
      Finset.Ico (ρ j) (ρ j + transportTime i j) ⊆ occupied := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hk⟩
  have hfirst (j : Job i) : time (σ 0 j) + 1 ≤ time (ρ j) :=
    compressedTime_separates (hmachineSlots 0 j) (hprecedence j).1
  have hsecond (j : Job i) : time (ρ j) + transportTime i j ≤ time (σ 1 j) :=
    compressedTime_separates (hrobotSlots j) (hprecedence j).2
  have htime (s : ℕ) : time s ≤ ∑ j, (transportTime i j + 2) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  refine ⟨fun m j => time (σ m j), fun j => time (ρ j), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_,
    fun m j => htime (σ m j), fun j => htime (ρ j)⟩
  · intro m
    refine ⟨?_, fun j k h => ?_⟩
    swap
    · change time (σ m k) < time (σ m j) at h
      exact Nat.succ_le_of_lt h
    intro j k he
    apply (hmachines m).1
    rcases lt_trichotomy (σ m j) (σ m k) with h | h | h
    · have := compressedTime_separates (hmachineSlots m j) (by omega : σ m j + 1 ≤ σ m k)
      change time (σ m j) = time (σ m k) at he
      change time (σ m j) + 1 ≤ time (σ m k) at this
      omega
    · exact h
    · have := compressedTime_separates (hmachineSlots m k) (by omega : σ m k + 1 ≤ σ m j)
      change time (σ m j) = time (σ m k) at he
      change time (σ m k) + 1 ≤ time (σ m j) at this
      omega
  · intro j
    dsimp only
    have := hfirst j
    have := hsecond j
    omega
  · exact fun j => ⟨hfirst j, hsecond j⟩
  · intro j k hjk
    exact (hrobot j k hjk).imp (compressedTime_separates (hrobotSlots j))
      (compressedTime_separates (hrobotSlots k))
  · refine le_trans (Finset.sum_le_sum_of_subset ?_) hcost
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have := compressedTime_le occupied (σ 1 j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change dueDate i j < time (σ 1 j) + 1 at hj'
      change time (σ 1 j) ≤ σ 1 j at this
      omega⟩

private def rowIndex (r : Row) := r.1
private def firstStart (r : Row) := r.2.1
private def robotStart (r : Row) := r.2.2.1
private def secondStart (r : Row) := r.2.2.2.1
private def robotEnd (r : Row) := r.2.2.2.2.1
private def lateWeight (r : Row) := r.2.2.2.2.2

private abbrev Local (job : ℕ × ℕ × ℕ) (r : Row) : Prop :=
  0 < rowIndex r ∧ firstStart r < robotStart r ∧ robotStart r + job.1 = robotEnd r ∧
    robotEnd r ≤ secondStart r ∧
    lateWeight r = if job.2.1 ≤ secondStart r then job.2.2 else 0

private def Compatible (a b : Row) : Prop :=
  rowIndex a = rowIndex b ∨
    firstStart a ≠ firstStart b ∧ secondStart a ≠ secondStart b ∧
      (robotEnd a ≤ robotStart b ∨ robotEnd b ≤ robotStart a)

private def Next (a b : Row) : Prop :=
  rowIndex b = 0 ∨ rowIndex a + 1 = rowIndex b

private def dummy : Row := (0, 0, 0, 0, 0, 0)

/-- Shift a list by one position, with a distinguished last row. -/
private def successors (rows : List Row) : List Row :=
  match rows with
  | [] => []
  | _ :: rs => rs ++ [dummy]

private theorem length_successors (rs : List Row) : (successors rs).length = rs.length := by
  cases rs <;> simp [successors]

private theorem successors_get {rs : List Row} {j : ℕ} (hj : j + 1 < rs.length) :
    (successors rs)[j]'(by rw [length_successors]; omega) = rs[j + 1] := by
  cases rs with
  | nil => simp at hj
  | cons r rs =>
    simp only [List.length_cons] at hj
    change (rs ++ [dummy])[j]'(by simp; omega) = rs[j]'(by omega)
    rw [List.getElem_append_left (by omega : j < rs.length)]

private theorem successors_last {rs : List Row} {j : ℕ}
    (hj : j < rs.length) (h : j + 1 = rs.length) :
    (successors rs)[j]'(by rwa [length_successors]) = dummy := by
  cases rs with
  | nil => simp at hj
  | cons r rs =>
    have he : j = rs.length := by simp at h; omega
    subst j
    simp [successors]

private theorem index_injective {rs : List Row}
    (hpos : ∀ j : Fin rs.length, 0 < rowIndex rs[j])
    (hnext : ∀ j : Fin rs.length,
      Next rs[j.val] ((successors rs)[j.val]'(by rw [length_successors]; exact j.isLt))) :
    Function.Injective (fun j : Fin rs.length => rowIndex rs[j]) := by
  have hstep (j : ℕ) (hj : j + 1 < rs.length) :
      rowIndex (rs[j]'(by omega)) + 1 = rowIndex rs[j + 1] := by
    have h := hnext ⟨j, by omega⟩
    change Next (rs[j]'(by omega))
      ((successors rs)[j]'(by rw [length_successors]; omega)) at h
    rw [successors_get hj] at h
    exact h.resolve_left (Nat.ne_of_gt (hpos ⟨j + 1, hj⟩))
  have hstrict (j k : ℕ) (hk : k < rs.length) (hjk : j < k) :
      rowIndex (rs[j]'(by omega)) < rowIndex rs[k] := by
    induction k with
    | zero => omega
    | succ k ih =>
      have he := hstep k hk
      by_cases h : j = k
      · subst j
        omega
      · have hh := ih (by omega) (by omega)
        omega
  intro j k h
  apply Fin.ext
  rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
  · exact (ne_of_lt (hstrict _ _ k.isLt hjk) h).elim
  · exact hjk
  · exact (ne_of_lt (hstrict _ _ j.isLt hjk) h.symm).elim

/-- The verifier's mathematical conditions on decoded certificates. -/
private def Checks (i : InstanceData) (c : Certificate) : Prop :=
  let (rows, costs, total) := c
  (∃ h : i.1.length = rows.length, ∀ j : Job i, Local (i.1.get j) (rows[j.val]'(h ▸ j.isLt))) ∧
  (∀ j : Fin rows.length,
    Next rows[j.val] ((successors rows)[j.val]'(by rw [length_successors]; exact j.isLt))) ∧
  (∀ a ∈ rows, ∀ b ∈ rows, Compatible a b) ∧
  (∃ h : rows.length = costs.length,
    ∀ j : Fin rows.length, lateWeight rows[j.val] = costs[j.val]'(h ▸ j.isLt)) ∧
  costs.sum = total ∧ total ≤ i.2

private theorem checksPoly : Test fun z : InstanceData × Certificate => Checks z.1 z.2 := by
  have h := Readable.input (Γ := InstanceData × Certificate)
  have rs := h.snd.fst
  have cs := h.snd.snd.fst
  have total := h.snd.snd.snd
  have next : Readable (fun z : InstanceData × Certificate => successors z.2.1) := by
    obtain ⟨f, hf, hd⟩ := rs
    refine ⟨_, polyIte (polyFrameLt (polyConst []) hf)
      (StreamScan.polyAppend (hf.comp polyAfterFrame) (polyConst (delimit (bitEncode dummy))))
      (polyConst []), ?_⟩
    rintro s ⟨i, rows, c⟩ hs
    have hr : bitDecode (f s) = some rows := hd _ _ hs
    rw [frameLt_decode hr]
    cases rows with
    | nil => rfl
    | cons a as => exact MaximumLeafSpanningTree.decode_shift hr (bitDecode_bitEncode dummy)
  have zip {α β : Type} (p : α → β → Prop) (as : List α) (bs : List β) :
      List.Forall₂ p as bs ↔ ∃ e : as.length = bs.length,
        ∀ j : Fin as.length, p as[j.val] (bs[j.val]'(e ▸ j.isLt)) := by
    rw [List.forall₂_iff_get]
    exact ⟨fun h => ⟨h.1, fun j => h.2 j j.isLt _⟩, fun ⟨e, h⟩ => ⟨e, fun k hk _ => h ⟨k, hk⟩⟩⟩
  have hn (rows : List Row) : List.Forall₂ Next rows (successors rows) ↔
      ∀ j : Fin rows.length, Next rows[j.val]
        ((successors rows)[j.val]'(by rw [length_successors]; exact j.isLt)) := by
    rw [zip]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(length_successors rows).symm, h⟩⟩
  simp only [Checks, List.get_eq_getElem, ← hn, ← zip Local, ← zip (fun r n => lateWeight r = n)]
  refine Test.and (BusRouting.Reads.zip h.fst.fst rs ?_) (Test.and
    (BusRouting.Reads.zip rs next ?_) (Test.and (Test.all rs (Test.all rs.lift ?_)) (Test.and
      (BusRouting.Reads.zip rs cs ?_) ((Test.eq cs.sum total).and (Test.le total h.fst.snd)))))
  · have t := (Readable.input (Γ := (InstanceData × Certificate) × (ℕ × ℕ × ℕ) × Row)).snd
    have j := t.fst
    have r := t.snd
    have late := Test.le j.snd.fst r.snd.snd.snd.fst
    have w := r.snd.snd.snd.snd.snd
    simp only [Local, eq_ite_iff]
    exact (Test.lt (.const 0) r.fst).and ((Test.lt r.snd.fst r.snd.snd.fst).and
      ((Test.eq (r.snd.snd.fst.add j.fst) r.snd.snd.snd.snd.fst).and
        ((Test.le r.snd.snd.snd.snd.fst r.snd.snd.snd.fst).and
          ((late.and (Test.eq w j.snd.snd)).or (late.not.and (Test.eq w (.const 0)))))))
  · have t := (Readable.input (Γ := (InstanceData × Certificate) × Row × Row)).snd
    exact (Test.eq t.snd.fst (.const 0)).or (Test.eq (t.fst.fst.add (.const 1)) t.snd.fst)
  · have t := Readable.input (Γ := ((InstanceData × Certificate) × Row) × Row)
    have a := t.fst.snd
    have b := t.snd
    exact (Test.eq a.fst b.fst).or ((Test.eq a.snd.fst b.snd.fst).not.and
      ((Test.eq a.snd.snd.snd.fst b.snd.snd.snd.fst).not.and
        ((Test.le a.snd.snd.snd.snd.fst b.snd.snd.fst).or
          (Test.le b.snd.snd.snd.snd.fst a.snd.snd.fst))))
  · exact Test.eq Readable.input.snd.fst.snd.snd.snd.snd.snd Readable.input.snd.snd

private theorem late_sum {i : InstanceData} (s : Job i → ℕ) :
    (∑ j, if dueDate i j ≤ s j then weight i j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < s j + 1), weight i j := by
  rw [Finset.sum_filter]
  simp only [Nat.lt_succ_iff]

private theorem checks_sound {i : InstanceData} {c : Certificate} (h : Checks i c) :
    RobotFlowShopUnitWeightedLateJobsFeasible i := by
  obtain ⟨rs, cs, total⟩ := c
  obtain ⟨⟨hlen, hlocal⟩, hnext, hpair, ⟨hclen, hcost⟩, hsum, htotal⟩ := h
  let r (j : Job i) : Row := rs[j.val]'(hlen ▸ j.isLt)
  let s (m : Fin 2) (j : Job i) := if m = 0 then firstStart (r j) else secondStart (r j)
  let ρ (j : Job i) := robotStart (r j)
  have hl (j : Job i) :
      0 < rowIndex (r j) ∧ firstStart (r j) < ρ j ∧
        ρ j + transportTime i j = robotEnd (r j) ∧ robotEnd (r j) ≤ secondStart (r j) ∧
        lateWeight (r j) = if dueDate i j ≤ secondStart (r j) then weight i j else 0 :=
    hlocal j
  have hpos (j : Fin rs.length) : 0 < rowIndex rs[j] :=
    (hlocal ⟨j.val, hlen.symm ▸ j.isLt⟩).1
  have hinj := index_injective hpos hnext
  have hs0 (j : Job i) : s 0 j = firstStart (r j) := rfl
  have hs1 (j : Job i) : s 1 j = secondStart (r j) := rfl
  have hr (j k : Job i) (hjk : j ≠ k) :
      firstStart (r j) ≠ firstStart (r k) ∧ secondStart (r j) ≠ secondStart (r k) ∧
        (robotEnd (r j) ≤ ρ k ∨ robotEnd (r k) ≤ ρ j) := by
    have hc := hpair (r j) (List.getElem_mem (hlen ▸ j.isLt))
      (r k) (List.getElem_mem (hlen ▸ k.isLt))
    apply hc.resolve_left
    intro he
    have h' := @hinj ⟨j.val, hlen ▸ j.isLt⟩ ⟨k.val, hlen ▸ k.isLt⟩ he
    exact hjk (Fin.ext (congrArg (fun k : Fin rs.length => k.val) h'))
  refine ⟨s, ρ, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro m
    refine ⟨?_, fun j k h => ?_⟩
    swap
    · change s m k + 1 ≤ s m j
      omega
    intro j k he
    by_contra hd
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · exact (hr j k hd).1 (by simpa only [hs0] using he)
    · exact (hr j k hd).2.1 (by simpa only [hs1] using he)
  · intro j
    rw [hs0, hs1]
    obtain ⟨_, h₁, h₂, h₃, _⟩ := hl j
    omega
  · intro j
    rw [hs0, hs1]
    obtain ⟨_, h₁, h₂, h₃, _⟩ := hl j
    omega
  · intro j k hjk
    rw [(hl j).2.2.1, (hl k).2.2.1]
    exact (hr j k hjk).2.2
  · rw [← late_sum (s 1)]
    have he : cs = List.ofFn (fun j : Job i => if dueDate i j ≤ s 1 j then weight i j else 0) := by
      apply List.ext_getElem
      · simpa using (hlen.trans hclen).symm
      · intro j hj _
        have jlt : j < i.1.length := (hlen.trans hclen).symm ▸ hj
        rw [List.getElem_ofFn]
        exact (hcost ⟨j, hclen.symm ▸ hj⟩).symm.trans (hl ⟨j, jlt⟩).2.2.2.2
    rw [he, List.sum_ofFn] at hsum
    exact hsum.le.trans htotal

private def jobCost (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (j : Job i) : ℕ :=
  if dueDate i j ≤ σ 1 j then weight i j else 0

private def scheduleRow (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ)
    (j : Job i) : Row :=
  (j.val + 1, σ 0 j, ρ j, σ 1 j, ρ j + transportTime i j, jobCost i σ j)

private def certificate (i : InstanceData) (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) :
    Certificate :=
  (List.ofFn (scheduleRow i σ ρ), List.ofFn (jobCost i σ), ∑ j, jobCost i σ j)

private theorem checks_complete {i : InstanceData} {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (h : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hcost : (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < σ 1 j + 1), weight i j) ≤ i.2) :
    Checks i (certificate i σ ρ) := by
  let rs := List.ofFn (scheduleRow i σ ρ)
  have hlen : i.1.length = rs.length := List.length_ofFn.symm
  have hindex (j : Fin rs.length) : rowIndex rs[j.val] = j.val + 1 := by
    simp [rs, scheduleRow, rowIndex]
  refine ⟨⟨hlen, ?_⟩, ?_, ?_, ⟨by simp, ?_⟩, List.sum_ofFn, ?_⟩
  · intro j
    change Local (i.1.get j) ((List.ofFn (scheduleRow i σ ρ))[j.val]'(hlen ▸ j.isLt))
    rw [List.getElem_ofFn]
    exact ⟨Nat.zero_lt_succ _, Nat.lt_of_succ_le (h.2.1 j).1, rfl, (h.2.1 j).2, rfl⟩
  · intro j
    change Next rs[j.val] ((successors rs)[j.val]'(by rw [length_successors]; exact j.isLt))
    have hjl : j.val < rs.length := j.isLt
    by_cases hj : j.val + 1 < rs.length
    · right
      rw [successors_get hj, hindex j]
      exact (hindex ⟨j.val + 1, hj⟩).symm
    · left
      rw [successors_last hjl (by omega)]
      rfl
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    by_cases hjk : j = k
    · exact Or.inl (congrArg (fun j => rowIndex (scheduleRow i σ ρ j)) hjk)
    · exact Or.inr ⟨fun he => hjk ((h.1.1 0).1 he), fun he => hjk ((h.1.1 1).1 he), h.2.2 j k hjk⟩
  · intro j
    simp [scheduleRow, lateWeight]
  · exact le_trans (late_sum (σ 1)).le hcost

private theorem certificate_short {x : List Bool} {i : InstanceData}
    (hi : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hb : ∀ m j, σ m j ≤ ∑ k, (transportTime i k + 2))
    (hr : ∀ j, ρ j ≤ ∑ k, (transportTime i k + 2)) :
    (bitEncode (certificate i σ ρ)).length ≤ 400 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hi
  have hj (j : Job i) : transportTime i j < 2 ^ (x.length + 1) ∧
      weight i j < 2 ^ (x.length + 1) := by
    let cost (a : ℕ × ℕ × ℕ) := max a.1.size a.2.2.size - 1
    have hsum := sum_le_of_decode cost (by
      intro s a ha
      obtain ⟨ht, hdw⟩ := decode_pair_fields ha
      have h₁ := size_decodeNat_le (firstFrame s)
      have h₂ := size_decodeNat_le (afterFrame (afterFrame s))
      rw [Option.some.inj ht] at h₁
      rw [Option.some.inj (decode_pair_fields hdw).2] at h₂
      have := length_frames s
      have := length_frames (afterFrame s)
      exact Nat.sub_le_iff_le_add.mpr (max_le (h₁.trans (by omega))
        (h₂.trans (by omega)))) (decode_pair_fields hi).1
    have hm := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) (i.1.get_mem j))).trans hsum
    have := length_frames x
    unfold cost at hm
    unfold transportTime weight
    exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩
  let n := x.length
  let m := 2 * n + 3
  have hpow : (2 : ℕ) ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ _ _
  have hp : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : ℕ)) n; omega
  have ht (j : Job i) : transportTime i j + 2 ≤ 2 ^ (n + 2) := by
    have := (hj j).1
    change transportTime i j < 2 ^ (n + 1) at this
    omega
  have hc (j : Job i) : jobCost i σ j ≤ 2 ^ (n + 2) := by
    have hw := (hj j).2
    change weight i j < 2 ^ (n + 1) at hw
    unfold jobCost
    split <;> omega
  have hsum (f : Job i → ℕ) (h : ∀ j, f j ≤ 2 ^ (n + 2)) :
      (∑ j, f j) < 2 ^ m := by
    calc
      (∑ j, f j) ≤ ∑ _ : Job i, 2 ^ (n + 2) := Finset.sum_le_sum fun j _ => h j
      _ = i.1.length * 2 ^ (n + 2) := by simp
      _ ≤ 2 ^ n * 2 ^ (n + 2) := Nat.mul_le_mul_right _ (hn.trans Nat.lt_two_pow_self.le)
      _ < 2 ^ m := by
        rw [← pow_add, show m = (n + (n + 2)) + 1 by dsimp [m]; omega, pow_succ]
        have := pow_pos (by decide : 0 < (2 : ℕ)) (n + (n + 2))
        omega
  have hfit : ∀ v ≤ ∑ j, (transportTime i j + 2), v.size ≤ m :=
    fun _ hv => Nat.size_le.mpr (hv.trans_lt (hsum _ ht))
  have hcost (j : Job i) : (jobCost i σ j).size ≤ m := by
    apply Nat.size_le.mpr
    exact (Finset.single_le_sum (f := jobCost i σ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      : jobCost i σ j ≤ ∑ k, jobCost i σ k).trans_lt (hsum _ hc)
  have hrow (j : Job i) : (bitEncode (scheduleRow i σ ρ j)).length ≤ 11 * m + 5 := by
    have hidx : (j.val + 1).size ≤ m :=
      (size_le_self _).trans (by dsimp [m, n]; omega)
    have he := hfit _ ((hs.2.1 j).2.trans (hb 1 j))
    have h₀ := hfit _ (hb 0 j)
    have h₁ := hfit _ (hb 1 j)
    have hρ := hfit _ (hr j)
    have hw := hcost j
    simp only [scheduleRow, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrows := length_bitEncode_list_le (l := List.ofFn (scheduleRow i σ ρ)) (m := 11 * m + 5)
    (fun _ ha => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha; exact hrow j)
  have hcosts := list_nat_encode_length_le (List.ofFn (jobCost i σ)) m
    (fun _ ha => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha; exact hcost j)
  have htotal := Nat.size_le.mpr (hsum _ hc)
  simp only [List.length_ofFn] at hrows hcosts
  simp only [certificate, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hlen := hrows.trans (Nat.mul_le_mul_right _ hn)
  have hclen := hcosts.trans (Nat.mul_le_mul_right _ hn)
  change _ ≤ 400 * (n + 1) ^ 2
  change _ ≤ n * (2 * (11 * m + 5) + 1) at hlen
  change _ ≤ n * (2 * m + 1) at hclen
  dsimp [m] at *
  nlinarith

/-- **F2;R1|p_ij=1;t_i|Σw_iU_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitWeightedLateJobs_mem_NP :
    robotFlowShopUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hn := polyDecodable_nat
  have hi : PolyDecodable InstanceData :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))) hn
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))))
      (polyDecodable_prod (polyDecodable_list hn) hn)
  refine DecodedInputTests.mem_NP_of_checks (good := RobotFlowShopUnitWeightedLateJobsFeasible)
    (check := Checks) hi hc (Polynomial.C 400 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checksPoly (fun _ _ h => checks_sound h) (fun x i hx hf => ?_)
  · cases hx : bitDecode (α := InstanceData) x <;>
      simp [robotFlowShopUnitWeightedLateJobsDec, hx, WellFormed]
  · obtain ⟨σ, ρ, hs, hcost, hb, hr⟩ := boundedSchedule hf
    exact ⟨certificate i σ ρ, checks_complete hs hcost,
      by simpa using certificate_short hx hs hb hr⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs
