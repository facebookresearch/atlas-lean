/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesDefs
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to two-machine open shop with two delay values

`satDec_polyManyOneRed_twoMachineOpenShopTwoDelayValues` uses binary PARTITION.
With deadline twice the delay, a zero-duration operation on the second machine
forces the entire first operation into one half of the time horizon.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

section Helpers

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance WellFormed)
open Finset

private def shop (xs : List ℕ) (d : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance :=
  (d, 0, xs.map (fun n => (n, 0, d)), 2 * d)

-- Count the occupied integer slots of any collection contained in one window.
private theorem capacity {ι : Type} (p s : ι → ℕ)
    (sep : ∀ i j, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i)
    (A : Finset ι) (a d : ℕ) (h : ∀ i ∈ A, a ≤ s i ∧ s i + p i ≤ a + d) :
    ∑ i ∈ A, p i ≤ d := by
  let slots (i : ι) := Ico (s i) (s i + p i)
  have dis : (A : Set ι).PairwiseDisjoint slots := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t hi hj
    have := sep i j hij
    simp only [slots, mem_Ico] at hi hj
    omega
  have sub : A.biUnion slots ⊆ Ico a (a + d) := by
    apply biUnion_subset.mpr
    intro i hi
    exact Ico_subset_Ico (h i hi).1 (h i hi).2
  simpa [card_biUnion dis, slots] using card_le_card sub

-- Place the selected indices first, breaking ties in both groups by list position.
private theorem arrange {n : ℕ} (p : Fin n → ℕ) (A : Finset (Fin n)) (d : ℕ)
    (ha : ∑ i ∈ A, p i = d) (hb : ∑ i ∈ Aᶜ, p i = d) :
    ∃ s : Fin n → ℕ, (∀ i, s i + p i ≤ d ∨ (d ≤ s i ∧ s i + p i ≤ 2 * d)) ∧
      ∀ i j, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i := by
  let offset (T : Finset (Fin n)) (i : Fin n) := ∑ j ∈ T.filter (· < i), p j
  have finish (T : Finset (Fin n)) (i : Fin n) :
      offset T i + p i = ∑ j ∈ insert i (T.filter (· < i)), p j := by
    rw [sum_insert (by simp), add_comm]
  have bound (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) :
      offset T i + p i ≤ ∑ j ∈ T, p j := by
    rw [finish]
    exact sum_le_sum_of_subset (insert_subset hi (filter_subset _ _))
  have earlier (T : Finset (Fin n)) (i j : Fin n) (hi : i ∈ T) (hij : i < j) :
      offset T i + p i ≤ offset T j := by
    rw [finish]
    apply sum_le_sum_of_subset
    apply insert_subset (mem_filter.mpr ⟨hi, hij⟩)
    intro k hk
    obtain ⟨hk, hki⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk, hki.trans hij⟩
  let s (i : Fin n) := if i ∈ A then offset A i else d + offset Aᶜ i
  have left (i) (hi : i ∈ A) : s i + p i ≤ d := by
    simpa [s, hi, ha] using bound A i hi
  have right (i) (hi : i ∉ A) : d ≤ s i ∧ s i + p i ≤ 2 * d := by
    have := (bound Aᶜ i (mem_compl.mpr hi)).trans hb.le
    rw [show s i = d + offset Aᶜ i by simp [s, hi]]
    omega
  refine ⟨s, fun i => (em (i ∈ A)).imp (left i) (right i), ?_⟩
  suffices h : ∀ i j, i < j → s i + p i ≤ s j ∨ s j + p j ≤ s i from
    fun i j hij => (lt_or_gt_of_ne hij).elim (h i j) (fun hji => (h j i hji).symm)
  intro i j hij
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · exact .inl (by simpa [s, hi, hj] using earlier A i j hi hij)
  · exact .inl ((left i hi).trans (right j hj).1)
  · exact .inr ((left j hj).trans (right i hi).1)
  · left
    simpa [s, hi, hj, Nat.add_assoc] using Nat.add_le_add_left
      (earlier Aᶜ i j (mem_compl.mpr hi) hij) d

private theorem shop_iff (xs : List ℕ) (d : ℕ) (ht : xs.sum = d * 2) :
    TwoMachineOpenShopTwoDelayValuesFeasible (shop xs d) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  have sub := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at sub
  have total (A : Finset (Fin xs.length)) :
      (∑ i ∈ A, xs.get i) + ∑ i ∈ Aᶜ, xs.get i = d * 2 := by
    rw [sum_add_sum_compl, ← ht]
    exact Fin.sum_univ_getElem xs
  have job (j : ℕ) (hj : j < xs.length) :
      (xs.map (fun n => (n, 0, d))).getD j (0, 0, 0) = (xs.get ⟨j, hj⟩, 0, d) := by
    rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
    rfl
  rw [sub]
  simp only [TwoMachineOpenShopTwoDelayValuesFeasible, shop, List.length_map]
  constructor
  · rintro ⟨s, t, he, hs, -, hd⟩
    let u (i : Fin xs.length) := s i
    have sep (i j : Fin xs.length) (hne : i ≠ j) :
        u i + xs.get i ≤ u j ∨ u j + xs.get j ≤ u i := by
      have h := hs i i.isLt j j.isLt (mt Fin.ext hne)
      rw [job i i.isLt, job j j.isLt] at h
      exact h
    let A := univ.filter fun i => u i + xs.get i ≤ d
    have l := capacity xs.get u sep A 0 d (by simp [A])
    have r := capacity xs.get u sep Aᶜ d d (by
      intro i hi
      obtain ⟨j, hj⟩ := i
      have hend := he j hj
      have hdelay := hd j hj
      rw [job j hj] at hend hdelay
      simp only [mem_compl, A, mem_filter, mem_univ, true_and, u] at hi
      dsimp only [u] at hend hdelay ⊢
      omega)
    have := total A
    exact ⟨A, by simp, by omega⟩
  · rintro ⟨A, -, ha⟩
    obtain ⟨s, hw, hs⟩ := arrange xs.get A d ha (by have := total A; omega)
    let u (j : ℕ) := if h : j < xs.length then s ⟨j, h⟩ else 0
    let v (j : ℕ) := if u j < d then 2 * d else 0
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [job j hj]
      have := hw ⟨j, hj⟩
      simp only [v, u, dite_eq_left hj]
      split <;> omega
    · intro j hj k hk hne
      rw [job j hj, job k hk]
      simp only [u, dite_eq_left hj, dite_eq_left hk]
      exact hs ⟨j, hj⟩ ⟨k, hk⟩ (mt (congrArg Fin.val) hne)
    · intro j hj k hk _
      rw [job j hj, job k hk]
      exact le_total (v j) (v k)
    · intro j hj
      rw [job j hj]
      have := hw ⟨j, hj⟩
      simp only [v, u, dite_eq_left hj]
      split <;> omega


open BitstringEncoding ComplexityTheory Partition Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private abbrev Word := List Bool

private def row (i x : Word) : Word :=
  delimit (delimit (frameAt (encodeNat i.length) (afterFrame x)) ++
    (delimit [] ++ firstFrame x))

private def rows (x : Word) : Word :=
  (List.range (marks [false] (afterFrame x)).length).flatMap fun j =>
    row (List.replicate j false) x

private def toShop (x : Word) : Word :=
  let b := firstFrame x
  delimit b ++ (delimit [] ++ (delimit (rows x) ++ (if b.isEmpty then [] else false :: b)))

private theorem poly_toShop : IsPolyTime toShop := by
  have ident : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  have binary : IsPolyTime (fun x : Word => encodeNat x.length) := by
    simpa only [Function.comp_def, firstFrame_delimit] using
      (polyAppend CardinalitySubsetSum.polyFramedLength (polyConst [])).comp polyFirstFrame
  have mark : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have table : IsPolyTime rows := by
    apply polyTabulate (polyAfterFrame.comp mark) ident (f := row)
    exact (polyPack (polyFrameAt (polyFirstFrame.comp binary)
      (polyAfterFrame.comp polyAfterFrame))
        (polyPack (polyConst []) (polyAfterFrame.comp polyFirstFrame))).comp polyDelimit
  exact polyPack polyFirstFrame (polyPack (polyConst []) (polyPack table
    (polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst [])
      (polyAppend (polyConst [false]) polyFirstFrame))))

private theorem rows_eq (xs : List ℕ) (d : ℕ) :
    rows (delimit (encodeNat d) ++ bitEncode xs) =
      bitEncode (xs.map fun n => (n, 0, d)) := by
  let ps := xs.map encodeNat
  have enc : bitEncode xs = (ps.map delimit).flatten := rfl
  have count (n : ℕ) : (List.replicate n [false]).flatten.length = n := by
    induction n <;> simp_all [List.replicate_succ]
  rw [rows, afterFrame_delimit, enc, marks_frames, count, show ps.length = xs.length by
    simp [ps]]
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro i hi _
  have h : i < xs.length := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, row, List.length_replicate,
    afterFrame_delimit, firstFrame_delimit, frameAt, undelimitBlocks_flatten_delimit,
    decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simpa [ps]), show ps[i]'(by simpa [ps]) =
    encodeNat xs[i] by simp [ps]]
  rfl

private theorem toShop_encode (xs : List ℕ) (d : ℕ) :
    toShop (encodeSS xs d) = bitEncode (shop xs d) := by
  have e : encodeSS xs d = delimit (encodeNat d) ++ bitEncode xs := by
    simp only [encodeSS, List.flatMap_def]
    change _ = delimit _ ++ ((xs.map encodeNat).map delimit).flatten
    rw [List.map_map]
    rfl
  have dbl : (if (encodeNat d).isEmpty then [] else false :: encodeNat d) =
      encodeNat (2 * d) := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · rfl
    · simp [Emit3.encodeNat_bit0 d h, Emit3.encodeNat_eq_nil, h.ne']
  simp only [e, toShop, rows_eq, firstFrame_delimit, dbl]
  rfl

private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed partitionDec twoMachineOpenShopTwoDelayValuesDec := by
  have valid := polyDecodable_list polyDecodable_nat (fun x => x) (polyDecode polyEncode)
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_toShop)
    (polyConst []), ?_⟩
  intro x
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have bad : twoMachineOpenShopTwoDelayValuesDec [] = false := rfl
    simp [partitionDec, hx, bad]
  | some xs =>
    have ht : (xs.map (· * 2)).sum = xs.sum * 2 := by
      simpa using List.sum_map_mul_right xs id 2
    have wf : WellFormed (shop (xs.map (· * 2)) xs.sum) := by simp [shop, WellFormed]
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hx, Function.comp_apply, Option.isSome_some, ite_true,
      reduceToSubsetSum, toShop_encode, twoMachineOpenShopTwoDelayValuesDec,
      bitDecode_bitEncode, decide_eq_true_eq, wf, true_and, shop_iff _ _ ht,
      feasible_iff_doubled_sublist]

end Helpers

/-- **SAT reduces to TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu (1996), Chapter 2, Theorem 4; Brucker and Knust
(classification tables). -/
public theorem satDec_polyManyOneRed_twoMachineOpenShopTwoDelayValues :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineOpenShopTwoDelayValuesDec
    := by
  obtain ⟨f, hf, h⟩ := Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨g, hg, k⟩ := partition_reduction
  exact ⟨g ∘ f, hf.comp hg, fun x => (h x).trans (k (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
