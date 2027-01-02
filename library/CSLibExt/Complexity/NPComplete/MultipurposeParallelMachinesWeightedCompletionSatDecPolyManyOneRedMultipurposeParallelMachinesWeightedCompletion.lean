/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to multipurpose parallel weighted-completion scheduling

This module proves
`satDec_polyManyOneRed_multipurposeParallelMachinesWeightedCompletion`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion

section Helpers

open Finset
open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeFeasible
    schedulingToMinimizeWeightedCompletionTimeDec)
open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible)

private theorem assign_intervals {n m : ℕ} (l σ : Fin n → ℕ)
    (hl : ∀ t, 0 < l t)
    (hr : ∀ u, (univ.filter fun t => σ t ≤ u ∧ u < σ t + l t).card ≤ m) :
    ∃ a : Fin n → ℕ, (∀ t, 1 ≤ a t ∧ a t ≤ min m n) ∧
      ∀ s t, s ≠ t → a s = a t → σ s + l s ≤ σ t ∨ σ t + l t ≤ σ s := by
  classical
  let d := min m n
  have hr' (u) : (univ.filter fun t => σ t ≤ u ∧ u < σ t + l t).card ≤ d :=
    le_min (hr u) ((card_le_card (filter_subset _ _)).trans_eq (by simp))
  have build (S : Finset (Fin n))
      (hS : ∀ u, (S.filter fun t => σ t ≤ u ∧ u < σ t + l t).card ≤ d) :
      ∃ a : Fin n → ℕ, (∀ t ∈ S, 1 ≤ a t ∧ a t ≤ d) ∧
        ∀ s ∈ S, ∀ t ∈ S, s ≠ t → a s = a t →
          σ s + l s ≤ σ t ∨ σ t + l t ≤ σ s := by
    induction S using Finset.induction_on_max_value σ with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert t S ht hmax ih =>
      obtain ⟨a, ha, hsep⟩ := ih fun u =>
        (card_le_card (filter_subset_filter _ (subset_insert t S))).trans (hS u)
      let R := S.filter fun s => σ s ≤ σ t ∧ σ t < σ s + l s
      have hcard : R.card < d := by
        have h := hS (σ t)
        rw [filter_insert, ite_eq_left (by exact ⟨le_rfl, by have := hl t; omega⟩),
          card_insert_of_notMem (fun h => ht (mem_filter.mp h).1)] at h
        exact h
      have free : ∃ c, 1 ≤ c ∧ c ≤ d ∧ c ∉ R.image a := by
        by_contra! h
        have hs : Icc 1 d ⊆ R.image a := fun c hc => h c (mem_Icc.mp hc).1 (mem_Icc.mp hc).2
        have hc := (card_le_card hs).trans (card_image_le)
        simp only [Nat.card_Icc] at hc
        omega
      obtain ⟨c, hc, hd, hf⟩ := free
      let b := Function.update a t c
      have old (s) (hs : s ∈ S) : b s = a s :=
        Function.update_of_ne (ne_of_mem_of_not_mem hs ht) _ _
      have new : b t = c := Function.update_self ..
      have ends (s) (hs : s ∈ S) (he : a s = c) : σ s + l s ≤ σ t := by
        by_contra! hn
        exact hf (mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, hmax s hs, hn⟩, he⟩)
      refine ⟨b, ?_, ?_⟩
      · intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · rw [new]
          exact ⟨hc, hd⟩
        · rw [old s hs]
          exact ha s hs
      · intro s hsInsert u huInsert hne he
        rcases mem_insert.mp hsInsert with hst | hsOld
        · subst s
          rcases mem_insert.mp huInsert with hut | huOld
          · exact (hne hut.symm).elim
          · right
            apply ends u huOld
            simpa only [new, old u huOld] using he.symm
        · rcases mem_insert.mp huInsert with hut | huOld
          · subst u
            left
            apply ends s hsOld
            simpa only [new, old s hsOld] using he
          · exact hsep s hsOld u huOld hne
              (by simpa only [old s hsOld, old u huOld] using he)
  obtain ⟨a, ha, hs⟩ := build univ hr'
  exact ⟨a, fun t => ha t (mem_univ _), fun s t => hs s (mem_univ _) t (mem_univ _)⟩

private def machines (m n : ℕ) : List ℕ :=
  (List.range n).flatMap fun k => if k + 1 ≤ m then [k + 1] else []

private theorem mem_machines (m n c : ℕ) :
    c ∈ machines m n ↔ 1 ≤ c ∧ c ≤ min m n := by
  simp only [machines, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, hc⟩
    split at hc
    · obtain rfl := List.mem_singleton.mp hc
      omega
    · simp at hc
  · rintro ⟨hc, hd⟩
    refine ⟨c - 1, by omega, ?_⟩
    rw [ite_eq_left (by omega)]
    simp only [List.mem_singleton]
    omega

private abbrev Source :=
  SchedulingToMinimizeWeightedCompletionTime.SchedulingToMinimizeWeightedCompletionTimeInstance

private abbrev target (i : Source) : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
  ((i.1, i.2.1.map (fun p => [(p.1, machines i.1 i.2.1.length)]), i.2.2),
    i.2.1.map Prod.snd)

private def operations (i : Source) : Operation (target i).1 ≃ Fin i.2.1.length where
  toFun t := ⟨t.1.val, by simpa [target] using t.1.isLt⟩
  invFun j := ⟨⟨j.val, by simp⟩,
    ⟨0, by simp [List.get_eq_getElem, List.getElem_map]⟩⟩
  left_inv t := by
    rcases t with ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    have hk0 : k = 0 := by
      change k < ((i.2.1.map _).get ⟨j, hj⟩).length at hk
      simp only [List.get_eq_getElem, List.getElem_map, List.length_singleton] at hk
      omega
    subst k
    rfl
  right_inv j := by rfl

private theorem operation_data (i : Source) (t : Operation (target i).1) :
    opLength (target i).1 t = i.2.1[(operations i t).val].1 ∧
      eligible (target i).1 t = machines i.1 i.2.1.length ∧
      MultipurposeParallelTwoMachinesWeightedCompletion.weight (target i) t.1 =
        i.2.1[(operations i t).val].2 := by
  rcases t with ⟨j, k⟩
  have hk : k.val = 0 := by
    have hlen : ((target i).1.2.1.get j).length = 1 := by
      change ((i.2.1.map _).get j).length = 1
      simp only [List.get_eq_getElem, List.getElem_map, List.length_singleton]
    have := k.isLt
    omega
  unfold opLength eligible MultipurposeParallelTwoMachinesWeightedCompletion.weight
  simp only [target, List.get_eq_getElem, List.getElem_map, List.getElem_cons_zero,
    hk, operations, Equiv.coe_fn_mk]
  rw [List.getD_eq_getElem _ _ (by simpa [target] using j.isLt)]
  simp

private theorem target_formed (i : Source)
    (hi : SchedulingToMinimizeWeightedCompletionTime.WellFormed i) : WellFormed (target i) := by
  have hn (p : ℕ × ℕ) (hp : p ∈ i.2.1) : 0 < i.2.1.length :=
    List.length_pos_of_mem hp
  have hm (p : ℕ × ℕ) (hp : p ∈ i.2.1) : machines i.1 i.2.1.length ≠ [] := by
    have h : 1 ∈ machines i.1 i.2.1.length := (mem_machines ..).mpr ⟨le_rfl, by
      have := hi.1
      have := hn p hp
      omega⟩
    exact List.ne_nil_of_mem h
  refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, hi.1, ?_⟩, by simp⟩
  · intro job hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
    simp
  · intro job hj o ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    obtain rfl := List.mem_singleton.mp ho
    exact hm p hp
  · intro job hj o ho M hM
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hj
    obtain rfl := List.mem_singleton.mp ho
    obtain ⟨hlo, hup⟩ := (mem_machines ..).mp hM
    exact ⟨hlo, hup.trans (min_le_left _ _)⟩
  · intro job hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
    rfl

private theorem target_feasible (i : Source)
    (hi : SchedulingToMinimizeWeightedCompletionTime.WellFormed i) :
    SchedulingToMinimizeWeightedCompletionTimeFeasible i ↔
      MultipurposeParallelTwoMachinesWeightedCompletionFeasible (target i) := by
  classical
  let e := operations i
  have length_eq (t) := (operation_data i t).1
  have eligible_eq (t) := (operation_data i t).2.1
  have weight_eq (t) := (operation_data i t).2.2
  have cost (σ : Fin i.2.1.length → ℕ) :
      (∑ t : Operation (target i).1,
        MultipurposeParallelTwoMachinesWeightedCompletion.weight (target i) t.1 *
          (σ (e t) + opLength (target i).1 t)) =
        SchedulingToMinimizeWeightedCompletionTime.weightedCompletionTime i σ := by
    apply Fintype.sum_equiv e
    intro t
    rw [length_eq, weight_eq]
    exact Nat.mul_comm _ _
  constructor
  · rintro ⟨σ, hr, hc⟩
    obtain ⟨a, ha, hs⟩ := assign_intervals
      (fun j => i.2.1[j.val].1) σ
      (fun j => (hi.2.1 _ (List.get_mem _ j)).1) hr
    refine ⟨a ∘ e, σ ∘ e, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t
      rw [eligible_eq]
      exact (mem_machines ..).mpr (ha (e t))
    · intro s t hne he _ _
      simpa only [Function.comp_apply, length_eq] using hs (e s) (e t) (e.injective.ne hne) he
    · intro j k k' hk
      have hlen : ((target i).1.2.1.get j).length = 1 := by
        simp [target, List.get_eq_getElem, List.getElem_map]
      have := k.isLt
      have := k'.isLt
      omega
    · change (∑ t : Operation (target i).1,
        MultipurposeParallelTwoMachinesWeightedCompletion.weight (target i) t.1 *
          (σ (e t) + opLength (target i).1 t)) ≤ i.2.2
      rw [cost]
      exact hc
  · rintro ⟨a, τ, hs, hc⟩
    let σ := τ ∘ e.symm
    refine ⟨σ, ?_, ?_⟩
    · intro u
      let R := SchedulingToMinimizeWeightedCompletionTime.running i σ u
      have hinj : Set.InjOn (a ∘ e.symm) R := by
        intro s hsR t htR he
        by_contra hne
        have hsr := (mem_filter.mp hsR).2
        have htr := (mem_filter.mp htR).2
        have hd := hs.2.1 (e.symm s) (e.symm t) (e.symm.injective.ne hne) he
          (by rw [length_eq]; exact (hi.2.1 _ (List.get_mem _ s)).1)
          (by rw [length_eq]; exact (hi.2.1 _ (List.get_mem _ t)).1)
        simp only [length_eq] at hd
        change σ s + i.2.1[s.val].1 ≤ σ t ∨ σ t + i.2.1[t.val].1 ≤ σ s at hd
        change σ s ≤ u ∧ u < σ s + i.2.1[s.val].1 at hsr
        change σ t ≤ u ∧ u < σ t + i.2.1[t.val].1 at htr
        omega
      have hb : R.image (a ∘ e.symm) ⊆ Icc 1 i.1 := by
        intro c hc
        obtain ⟨t, -, rfl⟩ := mem_image.mp hc
        have h := hs.1 (e.symm t)
        rw [eligible_eq] at h
        obtain ⟨hlo, hup⟩ := (mem_machines ..).mp h
        exact mem_Icc.mpr ⟨hlo, hup.trans (min_le_left _ _)⟩
      calc R.card = (R.image (a ∘ e.symm)).card := (card_image_of_injOn hinj).symm
        _ ≤ (Icc 1 i.1).card := card_le_card hb
        _ = i.1 := by simp
    · rw [← cost σ]
      simpa [σ] using hc


open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

private abbrev Bits := List Bool

private def count (x : Bits) : Bits := marks [false] (firstFrame (afterFrame x))

private def entry (x : Bits) (k : ℕ) : Bits :=
  frameAt (encodeNat k) (firstFrame (afterFrame x))

private def machineCode (x : Bits) : Bits :=
  (List.range (count x).length).flatMap fun k =>
    if k + 1 ≤ decodeNat (firstFrame x) then delimit (encodeNat (k + 1)) else []

private def jobCode (x : Bits) : Bits :=
  (List.range (count x).length).flatMap fun k =>
    delimit (delimit (delimit (normalizeNat (firstFrame (entry x k))) ++ machineCode x))

private def weightCode (x : Bits) : Bits :=
  (List.range (count x).length).flatMap fun k =>
    delimit (normalizeNat (afterFrame (entry x k)))

private def code (x : Bits) : Bits :=
  delimit (delimit (normalizeNat (firstFrame x)) ++
    (delimit (jobCode x) ++ normalizeNat (afterFrame (afterFrame x)))) ++ weightCode x

private def good (x : Bits) : Bool :=
  (bitDecode (α := Source) x).isSome && decide (0 < decodeNat (firstFrame x)) &&
    allF (fun _ p => decide (0 < decodeNat (firstFrame p)) &&
      decide (0 < decodeNat (afterFrame p))) [] (firstFrame (afterFrame x)) &&
    decide (0 < decodeNat (afterFrame (afterFrame x)))

private theorem polyLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have h (x : Bits) : firstFrame (delimit (encodeNat x.length)) = encodeNat x.length := by
    simpa only [List.append_nil] using firstFrame_delimit (encodeNat x.length) []
  simpa only [Function.comp_def, h] using
    CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame

private theorem polyCount : IsPolyTime count :=
  (polyAfterFrame.comp polyFirstFrame).comp (polyBlocks _ _ _)

private theorem polyMachineCode : IsPolyTime machineCode := by
  apply polyFlatMapRange (n := fun x => (count x).length)
    (f := fun x k => if k + 1 ≤ decodeNat (firstFrame x)
      then delimit (encodeNat (k + 1)) else [])
  · simpa only [Function.comp_def, Polynomial.eval_X] using
      polyCount.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize Polynomial.X)
  · have hk := polyFirstFrame.comp polyLength
    have hk' := (polyAppend polyFirstFrame (polyConst [false])).comp polyLength
    have hm := polyAfterFrame.comp polyFirstFrame
    have ht := polyNatLt hk hm
    convert polyIte ht (hk'.comp polyDelimit) (polyConst []) using 2 with s
    simp only [Function.comp_def, decode_encodeNat, List.length_append,
      List.length_singleton, Nat.lt_iff_add_one_le, decide_eq_true_eq]

private theorem polyEntry : IsPolyTime (fun s => entry (afterFrame s) (firstFrame s).length) :=
  polyFrameAt (polyFirstFrame.comp polyLength)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyJobCode : IsPolyTime jobCode := by
  apply polyFlatMapRange (n := fun x => (count x).length)
  · simpa only [Function.comp_def, Polynomial.eval_X] using
      polyCount.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize Polynomial.X)
  · exact (polyPack
      ((polyEntry.comp polyFirstFrame).comp
        Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
      (polyAfterFrame.comp polyMachineCode)).comp (polyDelimit.comp polyDelimit)

private theorem polyWeightCode : IsPolyTime weightCode := by
  apply polyFlatMapRange (n := fun x => (count x).length)
  · simpa only [Function.comp_def, Polynomial.eval_X] using
      polyCount.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize Polynomial.X)
  · exact ((polyEntry.comp polyAfterFrame).comp
      Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit

private theorem polyCode : IsPolyTime code := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact polyPack (polyPack (polyFirstFrame.comp hn)
    (polyPack polyJobCode ((polyAfterFrame.comp polyAfterFrame).comp hn))) polyWeightCode

private theorem polyGood : IsPolyTime good := by
  have hd : PolyDecodable Source := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hp := polyAllF (P := fun _ p => decide (0 < decodeNat (firstFrame p)) &&
      decide (0 < decodeNat (afterFrame p)))
    (IsPolyTime.combine Bool.and
      (polyNatLt (polyConst []) (polyAfterFrame.comp polyFirstFrame))
      (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame)))
    (polyConst []) (polyAfterFrame.comp polyFirstFrame)
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hd _ hid) (polyNatLt (polyConst []) polyFirstFrame)) hp)
    (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame))

private theorem decode_fields {x : Bits} {i : Source} (hx : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧
      bitDecode (α := List (ℕ × ℕ)) (firstFrame (afterFrame x)) = some i.2.1 ∧
      decodeNat (afterFrame (afterFrame x)) = i.2.2 := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hr
  change some (decodeNat (firstFrame x)) = some i.1 at hm
  change some (decodeNat (afterFrame (afterFrame x))) = some i.2.2 at hk
  exact ⟨Option.some.inj hm, hj, Option.some.inj hk⟩

private theorem count_decode {x : Bits} {i : Source} (hx : bitDecode x = some i) :
    (count x).length = i.2.1.length := by
  have hj := (decode_fields hx).2.1
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some _ at hj
  obtain ⟨bs, hb, hf⟩ := Option.bind_eq_some_iff.mp hj
  have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hf
  rw [count, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, marks_frames]
  simp [hlen]

private theorem entry_decode {x : Bits} {i : Source} (hx : bitDecode x = some i)
    {k : ℕ} (hk : k < i.2.1.length) :
    decodeNat (firstFrame (entry x k)) = i.2.1[k].1 ∧
      decodeNat (afterFrame (entry x k)) = i.2.1[k].2 := by
  have hj := frameAt_decode (decode_fields hx).2.1
    (j := encodeNat k) (by simpa using hk)
  simp only [decode_encodeNat] at hj
  obtain ⟨hp, hw⟩ := decode_pair_fields hj
  change some (decodeNat (firstFrame (entry x k))) = some i.2.1[k].1 at hp
  change some (decodeNat (afterFrame (entry x k))) = some i.2.1[k].2 at hw
  exact ⟨Option.some.inj hp, Option.some.inj hw⟩

private theorem flatMap_range {α β : Type} (l : List α) (f : ℕ → List β) (g : α → List β)
    (h : ∀ k (hk : k < l.length), f k = g l[k]) :
    (List.range l.length).flatMap f = l.flatMap g := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons, h 0 (by simp)]
    congr 1
    exact ih (fun k => f (k + 1)) (fun k hk => h (k + 1) (by simpa using hk))

private theorem encode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change delimit (bitEncode a) ++ bitEncode l = _
    rw [List.flatMap_cons, ih]

private theorem code_decode {x : Bits} {i : Source} (hx : bitDecode x = some i) :
    code x = bitEncode (target i) := by
  have hn := count_decode hx
  have hm := (decode_fields hx).1
  have hk := (decode_fields hx).2.2
  have hms : machineCode x = bitEncode (machines i.1 i.2.1.length) := by
    rw [machineCode, hn, hm, encode_list, machines, List.flatMap_assoc]
    apply List.flatMap_congr
    intro k _
    split <;> simp
  have hj : jobCode x = bitEncode (target i).1.2.1 := by
    rw [jobCode, hn, hms]
    conv_rhs => rw [encode_list]
    change _ = (i.2.1.map (fun p => [(p.1, machines i.1 i.2.1.length)])).flatMap
      (fun job => delimit (bitEncode job))
    rw [List.flatMap_map]
    apply flatMap_range
    intro k hk'
    have he := (entry_decode hx hk').1
    simp only [normalizeNat_eq_encode_decode, he]
    change _ = delimit (delimit (delimit (encodeNat i.2.1[k].1) ++
      bitEncode (machines i.1 i.2.1.length)) ++ [])
    rw [List.append_nil]
  have hw : weightCode x = bitEncode (target i).2 := by
    rw [weightCode, hn, encode_list]
    change _ = (i.2.1.map Prod.snd).flatMap (fun w => delimit (encodeNat w))
    rw [List.flatMap_map]
    apply flatMap_range
    intro k hk'
    have he := (entry_decode hx hk').2
    simp only [normalizeNat_eq_encode_decode, he]
  simp only [code, normalizeNat_eq_encode_decode, hm, hk, hj, hw]
  rfl

open Classical in
private theorem good_decode {x : Bits} {i : Source} (hx : bitDecode x = some i) :
    good x = decide (SchedulingToMinimizeWeightedCompletionTime.WellFormed i) := by
  have hall := allF_decode (decode_fields hx).2.1
    (P := fun _ p => decide (0 < decodeNat (firstFrame p)) &&
      decide (0 < decodeNat (afterFrame p))) (c := [])
    (Q := fun p : ℕ × ℕ => decide (0 < p.1 ∧ 0 < p.2)) (by
      intro b p hb
      obtain ⟨hl, hw⟩ := decode_pair_fields hb
      change some (decodeNat (firstFrame b)) = some p.1 at hl
      change some (decodeNat (afterFrame b)) = some p.2 at hw
      have hl' := Option.some.inj hl
      have hw' := Option.some.inj hw
      simp [hl', hw'])
  apply Bool.eq_iff_iff.mpr
  rw [good, hx, (decode_fields hx).1, (decode_fields hx).2.2, hall]
  simp [List.all_eq_true, SchedulingToMinimizeWeightedCompletionTime.WellFormed, and_assoc]

private def reduce (x : Bits) : Bits := if good x then code x else bitEncode
  (((0, [], 0) : MPMJobShopInstance), ([] : List ℕ))

private theorem polyReduce : IsPolyTime reduce :=
  polyIte polyGood polyCode (polyConst _)

private theorem reduce_correct (x : Bits) :
    schedulingToMinimizeWeightedCompletionTimeDec x =
      multipurposeParallelMachinesWeightedCompletionDec (reduce x) := by
  classical
  have reject : multipurposeParallelMachinesWeightedCompletionDec
      (bitEncode (((0, [], 0) : MPMJobShopInstance), ([] : List ℕ))) = false := by
    simp [multipurposeParallelMachinesWeightedCompletionDec, WellFormed,
      MultipurposeParallelMachinesMakespan.WellFormed]
  cases hx : bitDecode (α := Source) x with
  | none =>
    have hg : good x = false := by simp [good, hx]
    simp [schedulingToMinimizeWeightedCompletionTimeDec,
      hx, reduce, hg, reject]
  | some i =>
    by_cases hi : SchedulingToMinimizeWeightedCompletionTime.WellFormed i
    · have hg : good x = true := by simp [good_decode hx, hi]
      simp [schedulingToMinimizeWeightedCompletionTimeDec,
        hx, hi, reduce, hg, code_decode hx, multipurposeParallelMachinesWeightedCompletionDec,
        target_formed i hi, target_feasible i hi]
    · have hg : good x = false := by simp [good_decode hx, hi]
      simp [schedulingToMinimizeWeightedCompletionTimeDec,
        hx, hi, reduce, hg, reject]

end Helpers

open SchedulingToMinimizeWeightedCompletionTime

/-- **SAT reduces to `PMPM||Σw_iC_i`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS13] (Lageweg and Lenstra,
1977), via the case `μᵢ = {M₁, …, M_m}`; Brucker (2007), Chapter 10; Brucker and Knust,
*Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeParallelMachinesWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelMachinesWeightedCompletionDec
    := by
  obtain ⟨f, hf, he⟩ :=
    satDec_polyManyOneRed_schedulingToMinimizeWeightedCompletionTime
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
