/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Fin.Basic

/-!
# SAT reduces to TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS

This module proves `satDec_polyManyOneRed_twoProcessorFlowShopMaximumLateness`.
The construction uses a separator job and two batches of ordinary jobs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

section Helpers

open Finset MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def ordinary (B a : ℕ) : ℕ × ℕ × ℕ := (a, 2 * a, 6 * B)

private def shop (as : List ℕ) (B : ℕ) : TwoProcessorFlowShopMaximumLatenessInstance :=
  ((2 * B, B, 4 * B) :: as.map (ordinary B), 0, 0)

private def data (as : List ℕ) (B : ℕ) : Fin (as.length + 1) → ℕ × ℕ × ℕ :=
  Fin.cases (2 * B, B, 4 * B) (fun j => ordinary B (as.get j))

private theorem shop_eq (as : List ℕ) (B : ℕ) :
    shop as B = (List.ofFn (data as B), 0, 0) := by
  simp [shop, data, List.ofFn_succ]

private theorem feasible_shop (as : List ℕ) (B : ℕ) :
    TwoProcessorFlowShopMaximumLatenessFeasible (shop as B) ↔
    ∃ P Q : Fin (as.length + 1) → ℕ,
      (∀ i j, i ≠ j → P i + (data as B i).1 ≤ P j ∨ P j + (data as B j).1 ≤ P i) ∧
      (∀ i j, i ≠ j → Q i + (data as B i).2.1 ≤ Q j ∨ Q j + (data as B j).2.1 ≤ Q i) ∧
      (∀ i, P i + (data as B i).1 ≤ Q i) ∧
      ∀ i, Q i + (data as B i).2.1 ≤ (data as B i).2.2 := by
  rw [shop_eq]
  have hn : (List.ofFn (data as B)).length = as.length + 1 := List.length_ofFn
  let e : Fin (List.ofFn (data as B)).length ≃ Fin (as.length + 1) :=
    (Fin.castOrderIso hn).toEquiv
  have hd (j : Fin (List.ofFn (data as B)).length) :
      (List.ofFn (data as B)).get j = data as B (e j) := by
    rw [List.get_ofFn]
    rfl
  simp only [TwoProcessorFlowShopMaximumLatenessFeasible, Job, time₁, time₂, dueDate,
    hd, Nat.add_zero]
  constructor
  · rintro ⟨P, Q, hp, hq, hf, hl⟩
    refine ⟨P ∘ e.symm, Q ∘ e.symm, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simpa only [Function.comp_apply, e.apply_symm_apply] using
        hp (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    · intro i j hij
      simpa only [Function.comp_apply, e.apply_symm_apply] using
        hq (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    · intro i
      simpa only [Function.comp_apply, e.apply_symm_apply] using hf (e.symm i)
    · intro i
      simpa only [Function.comp_apply, e.apply_symm_apply] using hl (e.symm i)
  · rintro ⟨P, Q, hp, hq, hf, hl⟩
    exact ⟨P ∘ e, Q ∘ e, fun i j hij => hp (e i) (e j) (e.injective.ne hij),
      fun i j hij => hq (e i) (e j) (e.injective.ne hij), fun i => hf (e i), fun i => hl (e i)⟩

private theorem capacity {α : Type*} (s : Finset α) (p w : α → ℕ)
    (lo hi : ℕ) (hbound : ∀ i ∈ s, lo ≤ p i ∧ p i + w i ≤ hi)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i + w i ≤ p j ∨ p j + w j ≤ p i) :
    ∑ i ∈ s, w i ≤ hi - lo := by
  classical
  let slots (i) := Ico (p i) (p i + w i)
  have hd : (s : Set α).PairwiseDisjoint slots := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_Ico.mp hx
    have := mem_Ico.mp hy
    have := hsep i hi j hj hij
    omega
  have hs : s.biUnion slots ⊆ Ico lo hi := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    have := mem_Ico.mp hx
    have := hbound i hi
    exact mem_Ico.mpr (by omega)
  have := card_le_card hs
  rw [card_biUnion hd, Nat.card_Ico] at this
  simpa [slots] using this

private def earlier {n : ℕ} (s : Finset (Fin n)) (i : Fin n) := s.filter (· < i)

private theorem batch {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) (B : ℕ)
    (hs : ∑ i ∈ s, a i = B) :
    (∀ i ∈ s, (∑ j ∈ earlier s i, a j) + a i ≤ B) ∧
    ∀ i ∈ s, ∀ j ∈ s, i < j →
      (∑ k ∈ earlier s i, a k) + a i ≤ ∑ k ∈ earlier s j, a k := by
  have hne (i) : i ∉ earlier s i := by simp [earlier]
  constructor
  · intro i hi
    have h := sum_le_sum_of_subset (f := a)
      (insert_subset hi (filter_subset _ _) : insert i (earlier s i) ⊆ s)
    rw [sum_insert (hne i), hs] at h
    omega
  · intro i hi j _ hij
    have hsub : insert i (earlier s i) ⊆ earlier s j := by
      refine insert_subset (mem_filter.mpr ⟨hi, hij⟩) ?_
      intro k hk
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hk, hki.trans hij⟩
    have h := sum_le_sum_of_subset (f := a) hsub
    rw [sum_insert (hne i)] at h
    omega

private theorem forward (as : List ℕ) (B : ℕ)
    (ht : ∑ j : Fin as.length, as.get j = 2 * B)
    (s : Finset (Fin as.length)) (hs : ∑ j ∈ s, as.get j = B) :
    TwoProcessorFlowShopMaximumLatenessFeasible (shop as B) := by
  classical
  rw [feasible_shop]
  have hc : ∑ j ∈ sᶜ, as.get j = B := by
    have := sum_add_sum_compl s as.get
    omega
  obtain ⟨L, LL⟩ := batch as.get s B hs
  obtain ⟨R, RR⟩ := batch as.get sᶜ B hc
  let base (j) := if j ∈ s then 0 else 3 * B
  let offset (j) := if j ∈ s then B else 4 * B
  let group (j) := if j ∈ s then s else sᶜ
  let p (j) := base j + ∑ k ∈ earlier (group j) j, as.get k
  let q (j) := offset j + 2 * ∑ k ∈ earlier (group j) j, as.get k
  let P : Fin (as.length + 1) → ℕ := Fin.cases B p
  let Q : Fin (as.length + 1) → ℕ := Fin.cases (3 * B) q
  have bounds (j) : p j + as.get j ≤ q j ∧ q j + 2 * as.get j ≤ 6 * B ∧
      (j ∈ s → p j + as.get j ≤ B ∧ q j + 2 * as.get j ≤ 3 * B) ∧
      (j ∉ s → 3 * B ≤ p j ∧ 4 * B ≤ q j) := by
    by_cases hj : j ∈ s
    · have h := L j hj
      simp only [p, q, base, offset, group, hj, ite_true, zero_add, true_implies,
        not_true_eq_false, false_implies, and_true]
      omega
    · have h := R j (mem_compl.mpr hj)
      simp only [p, q, base, offset, group, hj, ite_false, false_implies,
        not_false_eq_true, true_implies, true_and]
      omega
  have sep (i j) (hij : i ≠ j) :
      (p i + as.get i ≤ p j ∧ q i + 2 * as.get i ≤ q j) ∨
      (p j + as.get j ≤ p i ∧ q j + 2 * as.get j ≤ q i) := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp only [p, q, base, offset, group, hi, hj, ite_true, zero_add]
      rcases lt_or_gt_of_ne hij with h | h
      · have := LL i hi j hj h
        omega
      · have := LL j hj i hi h
        omega
    · have := (bounds i).2.2.1 hi
      have := (bounds j).2.2.2 hj
      omega
    · have := (bounds i).2.2.2 hi
      have := (bounds j).2.2.1 hj
      omega
    · simp only [p, q, base, offset, group, hi, hj, ite_false]
      rcases lt_or_gt_of_ne hij with h | h
      · have := RR i (mem_compl.mpr hi) j (mem_compl.mpr hj) h
        omega
      · have := RR j (mem_compl.mpr hj) i (mem_compl.mpr hi) h
        omega
  have pair (i j : Fin (as.length + 1)) (hij : i ≠ j) :
      (P i + (data as B i).1 ≤ P j ∧ Q i + (data as B i).2.1 ≤ Q j) ∨
      (P j + (data as B j).1 ≤ P i ∧ Q j + (data as B j).2.1 ≤ Q i) := by
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;> intro h
    · exact (h rfl).elim
    · change (B + 2 * B ≤ p j ∧ 3 * B + B ≤ q j) ∨
        (p j + as.get j ≤ B ∧ q j + 2 * as.get j ≤ 3 * B)
      by_cases hj : j ∈ s
      · exact Or.inr ((bounds j).2.2.1 hj)
      · have := (bounds j).2.2.2 hj
        omega
    · change (p i + as.get i ≤ B ∧ q i + 2 * as.get i ≤ 3 * B) ∨
        (B + 2 * B ≤ p i ∧ 3 * B + B ≤ q i)
      by_cases hi : i ∈ s
      · exact Or.inl ((bounds i).2.2.1 hi)
      · have := (bounds i).2.2.2 hi
        omega
    · exact sep i j (fun e => h (congrArg Fin.succ e))
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact (pair i j h).imp And.left And.left
  · intro i j h
    exact (pair i j h).imp And.right And.right
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change B + 2 * B ≤ 3 * B
      omega
    · exact (bounds j).1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 3 * B + B + 0 ≤ 4 * B + 0
      omega
    · exact (bounds j).2.1

private theorem backward (as : List ℕ) (B : ℕ)
    (ht : ∑ j : Fin as.length, as.get j = 2 * B)
    (hf : TwoProcessorFlowShopMaximumLatenessFeasible (shop as B)) :
    ∃ s : Finset (Fin as.length), ∑ j ∈ s, as.get j = B := by
  classical
  rw [feasible_shop] at hf
  obtain ⟨P, Q, hp, hq, hflow, hlate⟩ := hf
  let a : Fin as.length → ℕ := as.get
  let p (j : Fin as.length) := P j.succ
  let q (j : Fin as.length) := Q j.succ
  let t := Q 0
  have clock : P 0 + 2 * B ≤ t ∧ t + B ≤ 4 * B := ⟨hflow 0, hlate 0⟩
  have flow (j) : p j + a j ≤ q j := hflow j.succ
  have late (j) : q j + 2 * a j ≤ 6 * B := hlate j.succ
  let s := univ.filter fun j => q j + 2 * a j ≤ t
  have left (j) (hj : j ∈ s) : p j + a j ≤ t := by
    have := (mem_filter.mp hj).2
    have := flow j
    omega
  have right (j) (hj : j ∈ sᶜ) : t + B ≤ q j := by
    have hn : ¬ q j + 2 * a j ≤ t := by simpa [s] using hj
    exact (hq 0 j.succ (Fin.succ_ne_zero j).symm).resolve_right hn
  let r := insert (0 : Fin (as.length + 1)) (s.image Fin.succ)
  have hzero : (0 : Fin (as.length + 1)) ∉ s.image Fin.succ := by simp
  have hprefix := capacity r P (fun i => (data as B i).1) 0 t (by
    intro j hj
    change j ∈ insert 0 (s.image Fin.succ) at hj
    refine ⟨Nat.zero_le _, ?_⟩
    rcases mem_insert.mp hj with he | he
    · subst j
      exact clock.1
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact left i hi) (fun i _ j _ hij => hp i j hij)
  dsimp only [r] at hprefix
  rw [sum_insert hzero, sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)] at hprefix
  change 2 * B + (∑ j ∈ s, a j) ≤ t - 0 at hprefix
  have hsuffix := capacity sᶜ q (fun j => 2 * a j) (t + B) (6 * B)
    (fun j hj => ⟨right j hj, late j⟩)
    (fun i _ j _ hij => hq i.succ j.succ ((Fin.succ_injective _).ne hij))
  rw [← mul_sum] at hsuffix
  have htotal : (∑ j ∈ s, a j) + (∑ j ∈ sᶜ, a j) = 2 * B :=
    (sum_add_sum_compl s a).trans ht
  refine ⟨s, ?_⟩
  change (∑ j ∈ s, a j) = B
  omega

private theorem schedule_doubled (as : List ℕ) :
    TwoProcessorFlowShopMaximumLatenessFeasible (shop (as.map (· * 2)) as.sum) ↔
      Partition.PartitionFeasible as := by
  classical
  let bs := as.map (· * 2)
  have ht : ∑ j : Fin bs.length, bs.get j = 2 * as.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
    simpa [bs, Nat.mul_comm] using List.sum_map_mul_right as id 2
  have he : (List.finRange bs.length).map bs.get = bs := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hs := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange bs.length) bs.get as.sum
  rw [he] at hs
  rw [Partition.feasible_iff_doubled_sublist, hs]
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := backward bs as.sum ht hf
    exact ⟨s, by simp, hs⟩
  · rintro ⟨s, _, hs⟩
    exact forward bs as.sum ht s hs

private def row (x : List Bool) (j : ℕ) : List Bool :=
  bitEncode (ordinary (decodeNat (firstFrame x))
    (decodeNat (frameAt (encodeNat j) (afterFrame x))))

private def writeJobs (x : List Bool) : List Bool :=
  (List.range (FrameMap.frameMarks (afterFrame x)).length).flatMap fun j => delimit (row x j)

private def reframe (x : List Bool) : List Bool :=
  let B := decodeNat (firstFrame x)
  delimit (delimit (bitEncode ((2 * B, B, 4 * B) : ℕ × ℕ × ℕ)) ++ writeJobs x) ++ [false]

private theorem frameAt_nums (as : List ℕ) (j : ℕ) (hj : j < as.length) :
    frameAt (encodeNat j) (bitEncode as) = encodeNat as[j] := by
  change (match undelimitBlocks ((as.map encodeNat).map delimit).flatten with
    | some bs => bs.getD (decodeNat (encodeNat j)) []
    | none => []) = _
  rw [undelimitBlocks_flatten_delimit, decode_encodeNat]
  simp [hj]

private theorem writeJobs_eq (as : List ℕ) (B : ℕ) :
    writeJobs (Cslib.Complexity.Karp.encodeSS as B) = bitEncode (as.map (ordinary B)) := by
  have hx : Cslib.Complexity.Karp.encodeSS as B = delimit (encodeNat B) ++ bitEncode as := by
    change delimit (encodeNat B) ++ (as.map (fun a => delimit (encodeNat a))).flatten =
      delimit (encodeNat B) ++ ((as.map encodeNat).map delimit).flatten
    rw [List.map_map]
    rfl
  have hm : (FrameMap.frameMarks (bitEncode as)).length = as.length := by
    change (FrameMap.frameMarks ((as.map encodeNat).map delimit).flatten).length = _
    rw [FrameMap.frameMarks_frames]
    simp
  simp only [writeJobs, hx, afterFrame_delimit, hm, List.flatMap_def]
  change ((List.range as.length).map (fun j => delimit (row (delimit (encodeNat B) ++
    bitEncode as) j))).flatten = (((as.map (ordinary B)).map bitEncode).map delimit).flatten
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  have hj : j < as.length := by simpa using h₁
  simp [row, firstFrame_delimit, afterFrame_delimit, frameAt_nums as j hj,
    decode_encodeNat, List.getElem_range]

private theorem reframe_eq (as : List ℕ) (B : ℕ) :
    reframe (Cslib.Complexity.Karp.encodeSS as B) = bitEncode (shop as B) := by
  rw [reframe, writeJobs_eq]
  have hx : Cslib.Complexity.Karp.encodeSS as B = delimit (encodeNat B) ++ bitEncode as := by
    change delimit (encodeNat B) ++ (as.map (fun a => delimit (encodeNat a))).flatten =
      delimit (encodeNat B) ++ ((as.map encodeNat).map delimit).flatten
    rw [List.map_map]
    rfl
  rw [hx, firstFrame_delimit, decode_encodeNat]
  rfl

private theorem polyRow : IsPolyTime fun s =>
    delimit (row (afterFrame s) (firstFrame s).length) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hd (p : List Bool) : firstFrame (delimit p) = p := by
    simpa only [List.append_nil] using firstFrame_delimit p []
  have index : IsPolyTime fun s => encodeNat (firstFrame s).length :=
    by simpa only [Function.comp_def, hd] using
      (f.comp CardinalitySubsetSum.polyFramedLength).comp f
  have value := polyFrameAt index (g.comp g)
  have norm := polyEncodeAdd value (polyConst [])
  have twice := polyEncodeMul (polyConst (encodeNat 2)) value
  have deadline := polyEncodeMul (polyConst (encodeNat 6)) (g.comp f)
  have hz : decodeNat ([] : List Bool) = 0 := rfl
  convert (polyPack norm (polyPack twice deadline)).comp polyDelimit using 2 with s
  simp only [row, ordinary, bitEncode, hz, Nat.add_zero, decode_encodeNat]
  rfl

private theorem polyWriteJobs : IsPolyTime writeJobs := by
  change IsPolyTime fun x =>
    (List.range (FrameMap.frameMarks (afterFrame x)).length).flatMap fun j => delimit (row x j)
  have marks : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  simpa only [Function.comp_def, List.length_replicate, id_eq] using
    (polyTabulate (f := fun i c => delimit (row c i.length))
      (polyAfterFrame.comp marks) hid polyRow)

private theorem polyReframe : IsPolyTime reframe := by
  have f := polyFirstFrame
  have norm := polyEncodeAdd f (polyConst [])
  have twice := polyEncodeMul (polyConst (encodeNat 2)) f
  have four := polyEncodeMul (polyConst (encodeNat 4)) f
  have clock := (polyPack twice (polyPack norm four)).comp polyDelimit
  have hz : decodeNat ([] : List Bool) = 0 := rfl
  convert polyAppend ((polyAppend clock polyWriteJobs).comp polyDelimit)
    (polyConst [false]) using 2 with s
  simp only [reframe, bitEncode, hz, Nat.add_zero, decode_encodeNat]
  rfl

private def reduce (x : List Bool) : List Bool :=
  reframe (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))

private theorem reduce_correct (x : List Bool) :
    Cslib.Complexity.Karp.subsetSumDec x = twoProcessorFlowShopMaximumLatenessDec (reduce x) := by
  classical
  obtain ⟨as, henc⟩ : ∃ as : List ℕ, Partition.reduceFromSubsetSum x = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    cases Cslib.Complexity.Karp.SSVerify.decodeSS x with
    | none => exact ⟨[1], rfl⟩
    | some p => exact ⟨Partition.fromSubsetSum p.1 p.2, rfl⟩
  rw [Partition.reduceFromSubsetSum_correct, reduce, henc, Partition.reduceToSubsetSum,
    bitDecode_bitEncode, reframe_eq, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [twoProcessorFlowShopMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq, WellFormed, true_and]
  exact (schedule_doubled as).symm

end Helpers

/- The historical paper credit below is retained from the statement (not read; unverified). -/

/-- **SAT reduces to TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Lenstra, Rinnooy Kan, and Brucker (1977), Theorems 1(k) and
4(c); Brucker and Knust's classification (`F2||Lmax`). -/
public theorem satDec_polyManyOneRed_twoProcessorFlowShopMaximumLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFlowShopMaximumLatenessDec := by
  obtain ⟨f, hf, he⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  have hr : MetaMathlibExt.ComplexityTheory.IsPolyTime reduce :=
    (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyReframe
  exact ⟨reduce ∘ f, hf.comp hr, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
