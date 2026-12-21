/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLatenessDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to two-processor fixed-allocation maximum lateness

`satDec_polyManyOneRed_twoProcessorFixedAllocationMaxLateness` uses PARTITION.
For total weight D, processor 1 is busy until D, then a joint task occupies both
processors for one unit. The doubled weights must fill the two gaps on processor 0.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness

open BitstringEncoding ComplexityTheory Computability Cslib.Complexity

section Helpers

open Finset

private abbrev Job := ℕ × List ℕ × ℕ

private def instanceOf (d : ℕ) (js : List Job) : TwoProcessorFixedAllocationMaxLatenessInstance :=
  ((d, [1], d) :: (1, [0, 1], d + 1) :: js, 0, 0)

private theorem capacity {n : ℕ} (p s : Fin n → ℕ)
    (sep : ∀ i j, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i)
    (A : Finset (Fin n)) (a b : ℕ) (h : ∀ i ∈ A, a ≤ s i ∧ s i + p i ≤ b) :
    ∑ i ∈ A, p i ≤ b - a := by
  let I (i) := Ico (s i) (s i + p i)
  have dis : (A : Set _).PairwiseDisjoint I := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨ha, hb⟩ := mem_Ico.mp ht
    obtain ⟨hc, hd⟩ := mem_Ico.mp hu
    rcases sep i j hij with h | h <;> omega
  have sub : A.biUnion I ⊆ Ico a b := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    exact Ico_subset_Ico (h i hi).1 (h i hi).2 ht
  have hc := card_le_card sub
  rw [card_biUnion dis] at hc
  simpa [I] using hc

private theorem pack {n : ℕ} (p : Fin n → ℕ) (d : ℕ) (total : ∑ i, p i = d + d)
    (A : Finset (Fin n)) (ha : ∑ i ∈ A, p i = d) :
    ∃ s : Fin n → ℕ, (∀ i j, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i) ∧
      ∀ i, (s i + p i ≤ d ∨ d + 1 ≤ s i) ∧ s i + p i ≤ d + 1 + d := by
  let start (B : Finset (Fin n)) (i : Fin n) := ∑ k ∈ B.filter (· < i), p k
  have bound (B C : Finset (Fin n)) (i) (hi : i ∈ C) (hs : B.filter (· < i) ⊆ C) :
      start B i + p i ≤ ∑ k ∈ C, p k := by
    unfold start
    rw [add_comm, ← sum_insert (show i ∉ B.filter (· < i) by simp)]
    exact sum_le_sum_of_subset (insert_subset hi hs)
  have mono (B : Finset (Fin n)) (i j) (hi : i ∈ B) (hij : i < j) :
      start B i + p i ≤ start B j :=
    bound B _ i (mem_filter.mpr ⟨hi, hij⟩) fun k hk =>
      mem_filter.mpr ⟨(mem_filter.mp hk).1, lt_trans (mem_filter.mp hk).2 hij⟩
  let s (i) := if i ∈ A then start A i else d + 1 + start Aᶜ i
  have left (i) (hi : i ∈ A) : s i + p i ≤ d := by
    simp only [s, hi, ite_true]
    exact (bound A A i hi (filter_subset _ _)).trans ha.le
  have right (i) (hi : i ∉ A) : d + 1 ≤ s i ∧ s i + p i ≤ d + 1 + d := by
    have hc := sum_add_sum_compl A p
    have := bound Aᶜ Aᶜ i (mem_compl.mpr hi) (filter_subset _ _)
    simp only [s, hi, ite_false]
    omega
  have ordered (i j) (hij : i < j) : s i + p i ≤ s j ∨ s j + p j ≤ s i := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · exact .inl (by simpa only [s, hi, hj, ite_true] using mono A i j hi hij)
    · exact .inl ((left i hi).trans (by have := (right j hj).1; omega))
    · exact .inr ((left j hj).trans (by have := (right i hi).1; omega))
    · left
      have := mono Aᶜ i j (mem_compl.mpr hi) hij
      simp only [s, hi, hj, ite_false]
      omega
  refine ⟨s, fun i j h => (lt_or_gt_of_ne h).elim (ordered i j) (fun h => (ordered j i h).symm),
    fun i => ?_⟩
  by_cases hi : i ∈ A
  · have := left i hi
    omega
  · exact ⟨.inr (right i hi).1, (right i hi).2⟩

private theorem split_iff (d : ℕ) (js : List Job)
    (hj : ∀ i, (js.get i).2 = ([0], d + 1 + d))
    (ht : ∑ i, (js.get i).1 = d + d) :
    TwoProcessorFixedAllocationMaxLatenessFeasible (instanceOf d js) ↔
      ∃ A : Finset (Fin js.length), ∑ i ∈ A, (js.get i).1 = d := by
  let p := fun i => (js.get i).1
  unfold TwoProcessorFixedAllocationMaxLatenessFeasible instanceOf
  simp only [List.length_cons, Nat.add_zero]
  constructor
  · rintro ⟨s, sep, due⟩
    have hb := due 0
    have hc := due (Fin.succ 0)
    have hd := sep 0 (Fin.succ 0) (by simp) ⟨1, by simp, by simp⟩
    change s 0 + d ≤ d at hb
    change s (Fin.succ 0) + 1 ≤ d + 1 at hc
    change s 0 + d ≤ s (Fin.succ 0) ∨ s (Fin.succ 0) + 1 ≤ s 0 at hd
    have he : s (Fin.succ 0) = d := by omega
    let t (i : Fin js.length) := s i.succ.succ
    have mem (i : Fin js.length) : 0 ∈ (js.get i).2.1 := by rw [hj]; simp
    have dis (i j) (h : i ≠ j) : t i + p i ≤ t j ∨ t j + p j ≤ t i := by
      exact sep _ _ (by simpa using h : i.succ.succ ≠ j.succ.succ)
        ⟨0, mem i, mem j⟩
    let A := univ.filter fun i => t i + p i ≤ d
    have h₁ := capacity p t dis A 0 d fun i hi => ⟨Nat.zero_le _, (mem_filter.mp hi).2⟩
    have h₂ := capacity p t dis Aᶜ (d + 1) (d + 1 + d) fun i hi => by
      have hn : ¬ t i + p i ≤ d := fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hs : s (Fin.succ 0) + 1 ≤ t i ∨ t i + p i ≤ s (Fin.succ 0) :=
        sep (Fin.succ 0) i.succ.succ (fun e => Fin.succ_ne_zero i (Fin.succ_injective _ e.symm))
          ⟨0, by simp, mem i⟩
      have hu : t i + p i ≤ (js.get i).2.2 := due i.succ.succ
      rw [hj] at hu
      rw [he] at hs
      exact ⟨hs.resolve_right hn, hu⟩
    have eq := sum_add_sum_compl A p
    change ∑ i, p i = d + d at ht
    exact ⟨A, show ∑ i ∈ A, p i = d by omega⟩
  · rintro ⟨A, ha⟩
    obtain ⟨s, sep, due⟩ := pack p d ht A ha
    refine ⟨Fin.cases 0 (Fin.cases d s), ?_, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact fun h => (h rfl).elim
        | succ j =>
          cases j using Fin.cases with
          | zero => exact fun _ _ => .inl (Nat.zero_add d).le
          | succ j =>
            intro _ h
            change ∃ k ∈ ([1] : List ℕ), k ∈ (js.get j).2.1 at h
            rw [hj] at h
            simp at h
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact fun _ _ => .inr (Nat.zero_add d).le
          | succ j =>
            cases j using Fin.cases with
            | zero => exact fun h => (h rfl).elim
            | succ j => exact fun _ _ => (due j).1.symm
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            intro _ h
            change ∃ k ∈ (js.get i).2.1, k ∈ ([1] : List ℕ) at h
            rw [hj] at h
            simp at h
          | succ j =>
            cases j using Fin.cases with
            | zero => exact fun _ _ => (due i).1
            | succ j => exact fun h _ => sep i j (fun e => h (by rw [e]))
    · intro i
      cases i using Fin.cases with
      | zero => exact (Nat.zero_add d).le
      | succ i =>
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ i =>
          change s i + p i ≤ (js.get i).2.2
          rw [hj]
          exact (due i).2

private def job (d a : ℕ) : Job := (a, [0], d + 1 + d)

private def tasks (d : ℕ) (xs : List ℕ) :=
  instanceOf d ((xs.filter (· != 0)).map (job d))

private theorem accepts (d : ℕ) (xs : List ℕ) (hd : d ≠ 0) (ht : xs.sum = d + d) :
    twoProcessorFixedAllocationMaxLatenessDec (bitEncode (tasks d xs)) = true ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  classical
  let js := (xs.filter (· != 0)).map (job d)
  have hw : WellFormed (tasks d xs) := by
    refine ⟨by simp [tasks, instanceOf], ?_⟩
    intro j h
    simp only [tasks, instanceOf, List.mem_cons, List.mem_map, List.mem_filter] at h
    rcases h with rfl | rfl | ⟨a, ⟨_, ha⟩, rfl⟩
    · simp [Nat.pos_of_ne_zero hd]
    · simp
    · simp [job, Nat.pos_of_ne_zero (bne_iff_ne.mp ha)]
  have hj (i) : (js.get i).2 = ([0], d + 1 + d) := by simp [js, job]
  have hm : (List.finRange js.length).map (fun i => (js.get i).1) = xs.filter (· != 0) := by
    rw [show (fun i => (js.get i).1) = Prod.fst ∘ js.get from rfl,
      ← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [js, job, Function.comp_def]
  have hs : ∑ i, (js.get i).1 = d + d := by
    rw [← List.sum_ofFn, List.ofFn_eq_map, hm]
    simpa using ht
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange js.length)
    (fun i => (js.get i).1) d
  rw [hm] at hsub
  rw [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]
  change TwoProcessorFixedAllocationMaxLatenessFeasible (instanceOf d js) ↔ _
  rw [split_iff d js hj hs]
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  rw [← hsub]
  constructor
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys, hy.trans List.filter_sublist, he⟩
  · rintro ⟨ys, hy, he⟩
    exact ⟨_, hy.filter (· != 0), by simpa using he⟩

open PolynomialEncoding.StreamScan PolynomialEncoding.FrameLoop
open PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def entry (i x : Bits) : Bits :=
  let a := frameAt (encodeNat i.length) (afterFrame x)
  let d := decodeNat (firstFrame x)
  if a.isEmpty then [] else
    delimit (delimit a ++ (delimit (bitEncode ([0] : List ℕ)) ++ encodeNat (d + 1 + d)))

private def entries (x : Bits) :=
  (List.range (frameMarks (afterFrame x)).length).flatMap fun i =>
    entry (List.replicate i false) x

private theorem polyEntries : IsPolyTime entries := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  apply polyTabulate (polyAfterFrame.comp hm) hid (f := entry)
  have hi : IsPolyTime (fun s => encodeNat (firstFrame s).length) := by
    have he (u : Bits) : firstFrame (delimit u) = u := by
      simpa only [List.append_nil] using firstFrame_delimit u []
    simpa only [Function.comp_def, he] using
      (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have ha := polyFrameAt hi (polyAfterFrame.comp polyAfterFrame)
  have hd := polyAfterFrame.comp polyFirstFrame
  have h := polyEncodeAdd (polyEncodeAdd hd (polyConst (encodeNat 1))) hd
  simp only [decode_encodeNat] at h
  exact polyIte (ha.comp polyIsEmpty) (polyConst [])
    ((polyPack ha (polyPack (polyConst _) h)).comp polyDelimit)

private theorem entries_eq (xs : List ℕ) (d : ℕ) :
    entries (Karp.encodeSS xs d) = bitEncode ((xs.filter (· != 0)).map (job d)) := by
  let ps := xs.map encodeNat
  have enc : Karp.encodeSS xs d = delimit (encodeNat d) ++ (ps.map delimit).flatten := by
    simp [Karp.encodeSS, ps, List.flatMap_def, Function.comp_def]
  let emit (a : ℕ) := if a == 0 then [] else delimit (bitEncode (job d a))
  have step (i : ℕ) (hi : i < xs.length) :
      entry (List.replicate i false) (Karp.encodeSS xs d) = emit xs[i] := by
    simp only [entry, enc, firstFrame_delimit, afterFrame_delimit, frameAt,
      undelimitBlocks_flatten_delimit, List.length_replicate, decode_encodeNat,
      List.getD, ps, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]
    by_cases hz : xs[i] = 0
    · rw [hz]
      rfl
    · have hn : encodeNat xs[i] ≠ [] := fun h => hz (by
        have e := decode_encodeNat xs[i]
        rw [h] at e
        exact e.symm)
      simp only [List.isEmpty_iff, hn, ↓reduceIte, emit, beq_iff_eq, hz]
      rfl
  have count : (frameMarks (afterFrame (Karp.encodeSS xs d))).length = xs.length := by
    rw [enc, afterFrame_delimit, frameMarks_frames, List.length_replicate]
    exact List.length_map _
  have eq : (List.range xs.length).map (fun i =>
      entry (List.replicate i false) (Karp.encodeSS xs d)) = xs.map emit := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      exact step i (by simpa using h₂)
  rw [entries, count, List.flatMap_def, eq, ← List.flatMap_def]
  clear eq count step enc ps
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hz : a = 0
    · simpa [hz, emit] using ih
    · rw [List.filter_cons_of_pos (p := (· != 0)) (bne_iff_ne.mpr hz), List.map_cons,
        DenseSAT.Converter.bitEncode_cons, List.flatMap_cons, ih]
      simp [emit, hz]

private def trivialYes : TwoProcessorFixedAllocationMaxLatenessInstance :=
  ([(1, [0], 1)], 0, 0)

private def transform (x : Bits) : Bits :=
  let b := firstFrame x
  if b.isEmpty then bitEncode trivialYes else
    delimit (delimit (delimit b ++ (delimit (bitEncode ([1] : List ℕ)) ++ b)) ++
      (delimit (delimit (encodeNat 1) ++
        (delimit (bitEncode ([0, 1] : List ℕ)) ++ encodeNat (decodeNat b + 1))) ++ entries x)) ++
      bitEncode ((0 : ℕ), (0 : ℕ))

private theorem polyTransform : IsPolyTime transform := by
  have h := polyEncodeAdd polyFirstFrame (polyConst (encodeNat 1))
  simp only [decode_encodeNat] at h
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    (polyPack (polyPack (polyPack polyFirstFrame (polyPack (polyConst _) polyFirstFrame))
      (polyPack (polyPack (polyConst _) (polyPack (polyConst _) h)) polyEntries)) (polyConst _))

private theorem correct (xs : List ℕ) (d : ℕ) (ht : xs.sum = d + d) :
    twoProcessorFixedAllocationMaxLatenessDec (transform (Karp.encodeSS xs d)) = true ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  classical
  have hb : firstFrame (Karp.encodeSS xs d) = encodeNat d := firstFrame_delimit _ _
  simp only [transform, hb, entries_eq, decode_encodeNat, List.isEmpty_iff,
    ← decodeNat_eq_zero_iff]
  by_cases hd : d = 0
  · subst d
    refine iff_of_true ?_ ⟨[], List.nil_sublist _, rfl⟩
    change twoProcessorFixedAllocationMaxLatenessDec (bitEncode trivialYes) = true
    rw [twoProcessorFixedAllocationMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by simp [WellFormed, trivialYes], fun _ => 0,
      fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim, by simp [trivialYes]⟩
  · simp only [hd, ↓reduceIte]
    have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
        bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
    simpa only [tasks, instanceOf, pair, DenseSAT.Converter.bitEncode_cons,
      BinaryNatEncoding.bitEncode_nat] using accepts d xs hd ht

end Helpers

/-- **SAT reduces to TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE MAXIMUM LATENESS
(`P2|fixᵢ|L_max`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 2.8, by
reversing time; Brucker (2007), Table 11.2. -/
public theorem satDec_polyManyOneRed_twoProcessorFixedAllocationMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFixedAllocationMaxLatenessDec
    := by
  obtain ⟨f, hf, he⟩ := Karp.subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  refine ⟨transform ∘ Partition.reduceToSubsetSum ∘ Partition.reduceFromSubsetSum ∘ f,
    ((hf.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyTransform, fun x => ?_⟩
  obtain ⟨as, ha⟩ : ∃ as : List ℕ, Partition.reduceFromSubsetSum (f x) = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  simp only [Function.comp_apply, he, Partition.reduceFromSubsetSum_correct, ha,
    Partition.reduceToSubsetSum, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode, Partition.feasible_iff_doubled_sublist,
    correct]
  simp [mul_two]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationMaxLateness
