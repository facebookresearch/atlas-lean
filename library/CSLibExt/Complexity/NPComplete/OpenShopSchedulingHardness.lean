/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OpenShopSchedulingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to OPEN-SHOP SCHEDULING

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING;
T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23
(1976), 665-679, doi:10.1145/321978.321985.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling

open NoWaitFlowShopScheduling (WellFormed IsOpenShopSchedule taskLength)
open Partition BitstringEncoding ComplexityTheory Finset

private def row (n : ℕ) := [n, n, n]

private def shop (B : ℕ) (xs : List ℕ) : OpenShopSchedulingInstance :=
  (3, (B :: xs).map row, 3 * B)

-- A schedule indexed by the original list of durations, before mapping `row`.
private def Runs (B : ℕ) (ys : List ℕ) : Prop :=
  ∃ s : Fin 3 → Fin ys.length → ℕ,
    (∀ p, Function.Injective (s p)) ∧
    (∀ p j k, s p k < s p j → s p k + ys.get k ≤ s p j) ∧
    (∀ j p q, p ≠ q → Disjoint (Set.Ico (s p j) (s p j + ys.get j))
      (Set.Ico (s q j) (s q j + ys.get j))) ∧
    ∀ p j, s p j + ys.get j ≤ 3 * B

private theorem shop_runs (B : ℕ) (xs : List ℕ) :
    OpenShopSchedulingFeasible (shop B xs) ↔ Runs B (B :: xs) := by
  have get (n : ℕ) (p : Fin 3) : (row n).getD p 0 = n := by fin_cases p <;> rfl
  have ht (p : Fin 3) (i : Fin ((B :: xs).map row).length) :
      taskLength (shop B xs) p i = (B :: xs).getD i.val 0 := by
    simp only [taskLength, shop, List.get_eq_getElem, List.getElem_map, get]
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  have hd (i : Fin (B :: xs).length) : (B :: xs).get i = (B :: xs).getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl
  simp only [shop] at ht
  simp only [shop, OpenShopSchedulingFeasible, IsOpenShopSchedule, Runs, ht, hd]
  rw [List.length_map]

private theorem run_groups {ys : List ℕ} {B : ℕ} (hp : ∀ n ∈ ys, 0 < n)
    (g : Fin ys.length → Fin 3) (hg : ∀ a, ∑ j with g j = a, ys.get j ≤ B) :
    Runs B ys := by
  let prev (i : Fin ys.length) := univ.filter fun j => g j = g i ∧ j < i
  let offset (i) := ∑ j ∈ prev i, ys.get j
  have finish (i) : offset i + ys.get i = ∑ j ∈ insert i (prev i), ys.get j := by
    rw [sum_insert (by simp [prev]), add_comm]
  have bound (i) : offset i + ys.get i ≤ B := by
    rw [finish]
    refine (sum_le_sum_of_subset ?_).trans (hg (g i))
    refine insert_subset (by simp) ?_
    exact fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩
  have earlier (i j) (he : g i = g j) (hlt : i < j) : offset i + ys.get i ≤ offset j := by
    rw [finish]
    refine sum_le_sum_of_subset (insert_subset (by simp [prev, he, hlt]) ?_)
    intro k hk
    obtain ⟨hu, hki, hlt'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hu, hki.trans he, hlt'.trans hlt⟩
  -- `p + g i` is the time block on processor `p`, with addition modulo three.
  let s (p : Fin 3) i := (p + g i).val * B + offset i
  have before (p q i j) (h : p + g i < q + g j) : s p i + ys.get i ≤ s q j := by
    have hl := Nat.mul_le_mul_right B (show (p + g i).val + 1 ≤ (q + g j).val from h)
    rw [Nat.succ_mul] at hl
    unfold s
    have := bound i
    omega
  have sep (p i j) (hne : i ≠ j) : s p i + ys.get i ≤ s p j ∨ s p j + ys.get j ≤ s p i := by
    rcases lt_trichotomy (p + g i) (p + g j) with h | h | h
    · exact .inl (before p p i j h)
    · unfold s
      rw [h, add_assoc, add_assoc]
      exact (lt_or_gt_of_ne hne).imp (fun hij => Nat.add_le_add_left (earlier i j
        (add_left_cancel h) hij) _) (fun hji => Nat.add_le_add_left (earlier j i
        (add_left_cancel h.symm) hji) _)
    · exact .inr (before p p j i h)
  have pos (i) := hp _ (List.get_mem ys i)
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro p i j he
    by_contra h
    have := sep p i j h
    have := pos i
    have := pos j
    omega
  · intro p j k h
    exact (sep p k j (ne_of_apply_ne (s p) h.ne)).resolve_right (by omega)
  · intro i p q h
    apply Set.disjoint_left.mpr
    intro t ht hu
    obtain ⟨_, _⟩ := Set.mem_Ico.mp ht
    obtain ⟨_, _⟩ := Set.mem_Ico.mp hu
    rcases lt_or_gt_of_ne (show p + g i ≠ q + g i from mt add_right_cancel h) with h' | h'
    · have := before p q i i h'; omega
    · have := before q p i i h'; omega
  · intro p i
    have hl := Nat.mul_le_mul_right B (show (p + g i).val + 1 ≤ 3 from (p + g i).isLt)
    rw [Nat.succ_mul] at hl
    unfold s
    have := bound i
    omega

private theorem run_of_half {B : ℕ} {xs : List ℕ} (hB : 0 < B) (hp : ∀ n ∈ xs, 0 < n)
    (hs : xs.sum = B * 2) (S : Finset (Fin xs.length)) (hS : ∑ j ∈ S, xs.get j = B) :
    Runs B (B :: xs) := by
  have hsum := sum_add_sum_compl S xs.get
  rw [show ∑ j, xs.get j = xs.sum from Fin.sum_univ_getElem xs] at hsum
  have hc : ∑ j ∈ Sᶜ, xs.get j = B := by omega
  let g : Fin (B :: xs).length → Fin 3 :=
    Fin.cons 0 (fun i : Fin xs.length => if i ∈ S then 1 else 2)
  apply run_groups (by simpa using And.intro hB hp) g
  intro a
  rw [sum_filter]
  refine (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) =>
    if g i = a then (B :: xs).get i else 0)).le.trans ?_
  fin_cases a
  · simp [g, ite_eq_iff]
  · simpa [g, ite_eq_iff] using hS.le
  · have h : ∑ j, (if j ∈ Sᶜ then xs.get j else 0) = B := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, hc]
    simpa [g, ite_eq_iff] using h.le

private theorem half_of_run {B : ℕ} {xs : List ℕ} (hs : xs.sum = B * 2)
    (hr : Runs B (B :: xs)) : ∃ S : Finset (Fin xs.length), ∑ j ∈ S, xs.get j = B := by
  obtain ⟨s, hinj, hsep, hd, hfin⟩ := hr
  have sep (p q : Fin 3) (hne : p ≠ q) : s p 0 + B ≤ s q 0 ∨ s q 0 + B ≤ s p 0 := by
    have h : Disjoint (Set.Ico (s p 0) (s p 0 + B)) (Set.Ico (s q 0) (s q 0 + B)) :=
      hd 0 p q hne
    by_contra! hn
    exact Set.disjoint_left.mp h
      (Set.mem_Ico.mpr ⟨le_max_left (s p 0) (s q 0), by omega⟩)
      (Set.mem_Ico.mpr ⟨le_max_right _ _, by omega⟩)
  have middle : s 0 0 = B ∨ s 1 0 = B ∨ s 2 0 = B := by
    have hb (p) : s p 0 + B ≤ 3 * B := hfin p 0
    have := hb 0
    have := hb 1
    have := hb 2
    have := sep 0 1 (by decide)
    have := sep 0 2 (by decide)
    have := sep 1 2 (by decide)
    omega
  obtain ⟨p, hmid⟩ : ∃ p, s p 0 = B := by
    rcases middle with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  -- `p` is the processor on which job zero occupies the middle block.
  let t (i : Fin xs.length) := s p i.succ
  have window (i) : t i + xs.get i ≤ B ∨ 2 * B ≤ t i := by
    have ne : t i ≠ s p 0 := fun e => Fin.succ_ne_zero i (hinj p e)
    rcases lt_or_gt_of_ne ne with h | h
    · exact .inl ((show t i + xs.get i ≤ s p 0 from hsep p 0 i.succ h).trans hmid.le)
    · have : s p 0 + B ≤ t i := hsep p i.succ 0 h
      omega
  let slots (i) := Ico (t i) (t i + xs.get i)
  have capacity (S : Finset (Fin xs.length)) (a : ℕ)
      (h : ∀ i ∈ S, a ≤ t i ∧ t i + xs.get i ≤ a + B) : ∑ i ∈ S, xs.get i ≤ B := by
    have dis : (S : Set _).PairwiseDisjoint slots := by
      intro i _ j _ hne
      have ne : t i ≠ t j := fun e => hne (Fin.succ_injective _ (hinj p e))
      apply disjoint_left.mpr
      intro u hi hj
      simp only [slots, mem_Ico] at hi hj
      rcases lt_or_gt_of_ne ne with hij | hji
      · have : t i + xs.get i ≤ t j := hsep p j.succ i.succ hij
        omega
      · have : t j + xs.get j ≤ t i := hsep p i.succ j.succ hji
        omega
    have sub : S.biUnion slots ⊆ Ico a (a + B) := by
      intro u hu
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      exact Ico_subset_Ico (h i hi).1 (h i hi).2 hui
    simpa only [card_biUnion dis, slots, Nat.card_Ico, Nat.add_sub_cancel_left] using
      card_le_card sub
  let S := univ.filter fun i => t i + xs.get i ≤ B
  have left := capacity S 0 fun i hi => ⟨Nat.zero_le _, by simpa [S] using hi⟩
  have right := capacity Sᶜ (2 * B) fun i hi => by
    have hn : ¬ t i + xs.get i ≤ B := by simpa [S] using hi
    have hf : t i + xs.get i ≤ 3 * B := hfin p i.succ
    exact ⟨(window i).resolve_left hn, by omega⟩
  have hsum := sum_add_sum_compl S xs.get
  rw [show ∑ j, xs.get j = xs.sum from Fin.sum_univ_getElem xs] at hsum
  exact ⟨S, by omega⟩

private theorem shop_iff {B : ℕ} {xs : List ℕ} (hB : 0 < B) (hp : ∀ n ∈ xs, 0 < n)
    (hs : xs.sum = B * 2) :
    OpenShopSchedulingFeasible (shop B xs) ↔ ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = B := by
  have hh := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get B
  rw [← List.ofFn_eq_map, List.ofFn_get] at hh
  rw [shop_runs, hh]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := half_of_run hs h
    exact ⟨S, fun _ _ => List.mem_finRange _, hS⟩
  · rintro ⟨S, -, hS⟩
    exact run_of_half hB hp hs S hS

open Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def rowBits (b : List Bool) := delimit (delimit b ++ (delimit b ++ delimit b))

private theorem rowBits_encode (n : ℕ) : rowBits (encodeNat n) = delimit (bitEncode (row n)) := by
  simp [rowBits, row, bitEncode_cons, BinaryNatEncoding.bitEncode_nat,
    show bitEncode ([] : List ℕ) = [] from rfl]

private def itemBits (b : List Bool) := if b.isEmpty then [] else rowBits b

private def items (x : List Bool) :=
  (List.range (frameMarks x).length).flatMap fun i => itemBits (frameAt (bitEncode i) x)

-- `reduceToSubsetSum` returns the framed sum followed by the doubled entries.
-- Its error value `noSS` has nonzero first field and empty tail.
private def convertShop (x : List Bool) : List Bool :=
  if (firstFrame x).isEmpty then bitEncode ((3, [], 1) : OpenShopSchedulingInstance)
  else if (afterFrame x).isEmpty then []
  else delimit (encodeNat 3) ++ (delimit (rowBits (firstFrame x) ++ items (afterFrame x)) ++
    encodeNat (3 * decodeNat (firstFrame x)))

private theorem poly_convertShop : IsPolyTime convertShop := by
  have hr {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime (fun x => rowBits (f x)) :=
    (polyPack hf (polyPack hf (hf.comp polyDelimit))).comp polyDelimit
  have hi : IsPolyTime items := by
    apply polyFlatMapRange (n := fun x => (frameMarks x).length)
      (f := fun x i => itemBits (frameAt (bitEncode i) x))
    · exact PolyCount.length (polyScan marksStep (fun _ => []) false)
    · have h := polyFrameAt (PolyCount.length polyFirstFrame).binary polyAfterFrame
      exact polyIte (h.comp polyIsEmpty) (polyConst []) (hr h)
  have ht : IsPolyTime (fun x => encodeNat (3 * decodeNat (firstFrame x))) := by
    simpa only [decode_encodeNat] using polyEncodeMul (polyConst (encodeNat 3)) polyFirstFrame
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst [])
      (polyPack (polyConst (encodeNat 3))
        (polyPack (polyAppend (hr polyFirstFrame) (polyAfterFrame.comp hi)) ht)))

private theorem items_encode (xs : List ℕ) :
    items (bitEncode xs) = bitEncode ((xs.filter (· != 0)).map row) := by
  have count : (frameMarks (bitEncode xs)).length = xs.length := by
    change (frameMarks ((xs.map encodeNat).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have payloads : (List.range xs.length).map (fun i => frameAt (bitEncode i) (bitEncode xs)) =
      xs.map encodeNat := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have h : i < xs.length := by simpa using hi'
    simp only [List.getElem_map, List.getElem_range]
    change (match undelimitBlocks ((xs.map encodeNat).map delimit).flatten with
      | some bs => bs.getD (decodeNat (encodeNat i)) []
      | none => []) = _
    rw [undelimitBlocks_flatten_delimit, decode_encodeNat]
    simp [List.getElem?_eq_getElem h]
  rw [items, count]
  have hm := congrArg (List.flatMap itemBits) payloads
  simp only [List.flatMap_map] at hm
  rw [hm]
  clear hm count payloads
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [List.flatMap_cons, ih]
    by_cases hn : n = 0
    · subst n
      rfl
    · have h : encodeNat n ≠ [] := mt Emit3.encodeNat_eq_nil.mp hn
      rw [List.filter_cons_of_pos (by simp [hn]), List.map_cons, bitEncode_cons]
      rw [itemBits, ite_eq_right (by simp [h]), rowBits_encode]

private theorem convertShop_encode {xs : List ℕ} (h : 0 < xs.sum) :
    convertShop (encodeSS (xs.map (· * 2)) xs.sum) =
      bitEncode (shop xs.sum ((xs.map (· * 2)).filter (· != 0))) := by
  have hn : encodeNat xs.sum ≠ [] := mt Emit3.encodeNat_eq_nil.mp h.ne'
  have he : bitEncode (xs.map (· * 2)) ≠ [] := by
    cases xs with
    | nil => simp at h
    | cons n ns =>
      rw [List.map_cons, bitEncode_cons]
      simp [SSVerify.delimit_ne_nil]
  have bits : (xs.map (· * 2)).flatMap (fun n => delimit (encodeNat n)) =
      bitEncode (xs.map (· * 2)) := (bitEncode_eq_flatMap _).symm
  rw [convertShop, encodeSS, firstFrame_delimit, afterFrame_delimit, bits, items_encode,
    decode_encodeNat]
  rw [rowBits_encode, ite_eq_right (by simp [hn]), ite_eq_right (by simp [he]), ← bitEncode_cons]
  simp only [shop, List.map_cons, PolyTime.bitEncode_pair, BinaryNatEncoding.bitEncode_nat]

private theorem convertShop_correct (x : List Bool) :
    partitionDec x = openShopSchedulingDec (convertShop (reduceToSubsetSum x)) := by
  classical
  rw [partitionDec, reduceToSubsetSum]
  cases hx : bitDecode (α := List ℕ) x with
  | none => rfl
  | some xs =>
    change decide (PartitionFeasible xs) =
      openShopSchedulingDec (convertShop (encodeSS (xs.map (· * 2)) xs.sum))
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos xs.sum with h | h
    · have hf : PartitionFeasible xs := ⟨[], List.nil_sublist _, by simp [h]⟩
      have hy : OpenShopSchedulingFeasible (3, [], 1) :=
        ⟨fun _ => Fin.elim0, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,
         fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
      simp [hf, h, convertShop, encodeSS, show encodeNat 0 = [] from rfl,
        openShopSchedulingDec, WellFormed, hy]
    · let ys := (xs.map (· * 2)).filter (· != 0)
      have hp : ∀ n ∈ ys, 0 < n := fun n hn => Nat.pos_of_ne_zero (by
        simpa using (List.mem_filter.mp hn).2)
      have hw : WellFormed (shop xs.sum ys) := by simp [shop, WellFormed, row, h]
      have hs : ys.sum = xs.sum * 2 := by
        unfold ys
        rw [List.sum_filter_bne_zero]
        simpa using List.sum_map_mul_right xs id 2
      rw [convertShop_encode h, openShopSchedulingDec, bitDecode_bitEncode]
      simp only [decide_eq_true_eq, feasible_iff_doubled_sublist]
      change _ ↔ WellFormed (shop xs.sum ys) ∧ OpenShopSchedulingFeasible (shop xs.sum ys)
      rw [and_iff_right hw, shop_iff h hp hs]
      constructor
      · rintro ⟨s, hs, he⟩
        exact ⟨s.filter (· != 0), hs.filter _, (List.sum_filter_bne_zero s).trans he⟩
      · rintro ⟨s, hs, he⟩
        exact ⟨s, hs.trans List.filter_sublist, he⟩

/-- **SAT reduces to OPEN-SHOP SCHEDULING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS14]; Gonzalez and Sahni
(1976). -/
public theorem satDec_polyManyOneRed_openShopScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec openShopSchedulingDec := by
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ?_
  exact ⟨convertShop ∘ reduceToSubsetSum,
    MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_convertShop, convertShop_correct⟩

end MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
