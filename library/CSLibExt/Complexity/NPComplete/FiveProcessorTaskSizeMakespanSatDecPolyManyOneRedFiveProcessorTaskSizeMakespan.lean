/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Finset.Max
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to five-processor task scheduling

The reduction uses binary PARTITION. A weight `a` gives one duration `2a` job using two
processors, with zero weights omitted. The deadline is the sum of the weights. At most two
jobs run at once, so a feasible schedule gives two groups with equal total duration.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

open BitstringEncoding Computability Cslib.Complexity Cslib.Complexity.Karp Finset
open Partition PolynomialEncoding.StreamScan
open RCPSP (RCPSPInstance RCPSPFeasible)

private def instanceOf (ds : List ℕ) (D : ℕ) : RCPSPInstance :=
  (ds.map fun d => (d, 2), [], 5, D)

private def p (ds : List ℕ) (j : ℕ) : ℕ := ds.getD j 0

private theorem job_getD {ds : List ℕ} {j : ℕ} (hj : j < ds.length) :
    (ds.map fun d => (d, (2 : ℕ))).getD j (0, 0) = (p ds j, 2) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, p]

private def TwoJobSchedule (ds : List ℕ) (D : ℕ) : Prop :=
  ∃ s : ℕ → ℕ, (∀ j ∈ range ds.length, s j + p ds j ≤ D) ∧
    ∀ t, ∀ U ⊆ range ds.length,
      (∀ j ∈ U, s j ≤ t ∧ t < s j + p ds j) → U.card ≤ 2

private theorem feasible_iff_schedule (ds : List ℕ) (D : ℕ) :
    RCPSPFeasible (instanceOf ds D) ↔ TwoJobSchedule ds D := by
  classical
  have demand (l : List ℕ) (hl : ∀ j ∈ l, j < ds.length) :
      (l.map fun j => ((ds.map fun d => (d, (2 : ℕ))).getD j (0, 0)).2).sum =
        2 * l.length := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, job_getD (hl j (by simp))]
      rw [ih (fun k hk => hl k (by simp [hk]))]
      simp only [List.length_cons]
      omega
  unfold RCPSPFeasible
  dsimp only [instanceOf]
  simp only [List.length_map]
  constructor
  · rintro ⟨starts, -, hf, -, hc⟩
    have finish (j : ℕ) (hj : j ∈ range ds.length) : starts.getD j 0 + p ds j ≤ D := by
      simpa only [job_getD (mem_range.mp hj)] using hf j (mem_range.mp hj)
    refine ⟨fun j => starts.getD j 0, finish, ?_⟩
    intro t U hU ha
    by_contra! hcard
    obtain ⟨k, hk⟩ := card_pos.mp (by omega : 0 < U.card)
    have ht := lt_of_lt_of_le (ha k hk).2 (finish k (hU hk))
    have indices (j) (hj : j ∈ U.toList) : j < ds.length := mem_range.mp (hU (mem_toList.mp hj))
    refine hc t ht ⟨U.toList, U.nodup_toList, ?_, ?_⟩
    · intro j hj
      refine ⟨indices j hj, ?_⟩
      simpa only [job_getD (indices j hj)] using ha j (mem_toList.mp hj)
    · rw [demand _ indices, length_toList]
      omega
  · rintro ⟨s, hf, hc⟩
    let starts := (List.range ds.length).map s
    have hstart {j : ℕ} (hj : j < ds.length) : starts.getD j 0 = s j := by
      rw [List.getD_eq_getElem _ _ (by simpa [starts] using hj)]
      simp [starts]
    refine ⟨starts, by simp [starts], ?_, by simp, ?_⟩
    · intro j hj
      simpa only [hstart hj, job_getD hj] using hf j (mem_range.mpr hj)
    · rintro t - ⟨l, hnd, ha, hlarge⟩
      have indices (j) (hj : j ∈ l) := (ha j hj).1
      have hsmall := hc t l.toFinset
        (fun j hj => mem_range.mpr (indices j (List.mem_toFinset.mp hj))) (by
          intro j hj
          have hm := List.mem_toFinset.mp hj
          simpa only [hstart (indices j hm), job_getD (indices j hm)] using (ha j hm).2)
      rw [List.toFinset_card_of_nodup hnd] at hsmall
      rw [demand _ indices] at hlarge
      omega

private def load (ds : List ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, p ds j

-- The load assigned to a group fits by any time by which its original jobs have finished.
private theorem split_schedule {ds : List ℕ} {D : ℕ} (h : TwoJobSchedule ds D)
    (hp : ∀ d ∈ ds, 0 < d) :
    ∃ A B : Finset ℕ, A ∪ B = range ds.length ∧ Disjoint A B ∧
      load ds A ≤ D ∧ load ds B ≤ D := by
  classical
  obtain ⟨s, hf, hc⟩ := h
  let fits (S : Finset ℕ) := ∀ t, (∀ j ∈ S, s j + p ds j ≤ t) → load ds S ≤ t
  have extend {S : Finset ℕ} {j : ℕ} (hj : j ∉ S)
      (hfree : load ds S ≤ s j) : fits (insert j S) := by
    intro t ht
    have hfinish := ht j (mem_insert_self _ _)
    rw [load, sum_insert hj]
    unfold load at hfree
    omega
  suffices haux : ∀ T ⊆ range ds.length,
      ∃ A B : Finset ℕ, A ∪ B = T ∧ Disjoint A B ∧ fits A ∧ fits B by
    obtain ⟨A, B, hab, hd, ha, hb⟩ := haux _ subset_rfl
    exact ⟨A, B, hab, hd,
      ha D (fun j hj => hf j (hab ▸ mem_union_left B hj)),
      hb D (fun j hj => hf j (hab ▸ mem_union_right A hj))⟩
  intro T
  induction T using Finset.induction_on_max_value s with
  | empty => exact fun _ => ⟨∅, ∅, by simp, by simp, by simp [fits, load], by simp [fits, load]⟩
  | insert j T hj hmax ih =>
    intro hT
    obtain ⟨A, B, hab, hd, ha, hb⟩ := ih ((subset_insert j T).trans hT)
    have hA : A ⊆ T := hab ▸ subset_union_left
    have hB : B ⊆ T := hab ▸ subset_union_right
    have hjA : j ∉ A := fun h => hj (hA h)
    have hjB : j ∉ B := fun h => hj (hB h)
    have hjr := hT (mem_insert_self j T)
    have hpos : 0 < p ds j := by
      rw [p, List.getD_eq_getElem _ _ (mem_range.mp hjr)]
      exact hp _ (List.getElem_mem _)
    have hfree : load ds A ≤ s j ∨ load ds B ≤ s j := by
      by_contra! hbusy
      obtain ⟨a, haA, haEnd⟩ : ∃ a ∈ A, s j < s a + p ds a := by
        by_contra! h
        exact (Nat.not_le.mpr hbusy.1) (ha _ h)
      obtain ⟨b, hbB, hbEnd⟩ : ∃ b ∈ B, s j < s b + p ds b := by
        by_contra! h
        exact (Nat.not_le.mpr hbusy.2) (hb _ h)
      have hja : j ≠ a := fun e => hjA (e ▸ haA)
      have hjb : j ≠ b := fun e => hjB (e ▸ hbB)
      have hab' : a ≠ b := fun e => (Finset.disjoint_left.mp hd haA) (e ▸ hbB)
      have har : a ∈ range ds.length := hT (mem_insert_of_mem (hA haA))
      have hbr : b ∈ range ds.length := hT (mem_insert_of_mem (hB hbB))
      have hsub : {j, a, b} ⊆ range ds.length := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption
      have hcard := hc (s j) {j, a, b} hsub (by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact ⟨le_rfl, by omega⟩
        · exact ⟨hmax _ (hA haA), haEnd⟩
        · exact ⟨hmax _ (hB hbB), hbEnd⟩)
      simp [hja, hjb, hab'] at hcard
    rcases hfree with hfree | hfree
    · exact ⟨insert j A, B, by rw [insert_union, hab], by simpa [hjB] using hd,
        extend hjA hfree, hb⟩
    · exact ⟨A, insert j B, by rw [union_insert, hab], by simpa [hjA] using hd,
        ha, extend hjB hfree⟩

private theorem schedule_of_split {ds : List ℕ} {D : ℕ} {A B : Finset ℕ}
    (hab : A ∪ B = range ds.length) (hd : Disjoint A B)
    (ha : load ds A ≤ D) (hb : load ds B ≤ D) : TwoJobSchedule ds D := by
  let pre (S : Finset ℕ) (j : ℕ) := load ds (S.filter (· < j))
  let s (j : ℕ) := if j ∈ A then pre A j else pre B j
  have finish {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) :
      pre S j + p ds j = load ds (S.filter (· ≤ j)) := by
    have he : S.filter (· ≤ j) = insert j (S.filter (· < j)) := by
      ext k
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hk, hle⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inr ⟨hk, hlt⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hk, hlt⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨hk, hlt.le⟩
    rw [he, load, sum_insert (by simp), add_comm]
    rfl
  have mono {S T : Finset ℕ} (h : S ⊆ T) : load ds S ≤ load ds T :=
    sum_le_sum_of_subset h
  have sA {j : ℕ} (hj : j ∈ A) : s j = pre A j := ite_eq_left hj
  have sB {j : ℕ} (hj : j ∈ B) : s j = pre B j :=
    ite_eq_right fun hj' => Finset.disjoint_left.mp hd hj' hj
  refine ⟨s, ?_, ?_⟩
  · intro j hj
    rw [← hab, mem_union] at hj
    rcases hj with hj | hj
    · rw [sA hj, finish hj]
      exact (mono (filter_subset _ _)).trans ha
    · rw [sB hj, finish hj]
      exact (mono (filter_subset _ _)).trans hb
  · intro t U hU hr
    have atMostOne (S : Finset ℕ) (hs : ∀ j ∈ S, s j = pre S j) :
        (U.filter (· ∈ S)).card ≤ 1 := by
      have before {j k : ℕ} (hj : j ∈ S) (hk : k ∈ S) (hjk : j < k) :
          s j + p ds j ≤ s k := by
        rw [hs j hj, hs k hk, finish hj]
        apply mono
        intro i hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_of_le_of_lt (mem_filter.mp hi).2 hjk⟩
      apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨hjU, hjS⟩ := mem_filter.mp hj
      obtain ⟨hkU, hkS⟩ := mem_filter.mp hk
      rcases lt_trichotomy j k with h | h | h
      · have := before hjS hkS h
        have := (hr j hjU).2
        have := (hr k hkU).1
        omega
      · exact h
      · have := before hkS hjS h
        have := (hr k hkU).2
        have := (hr j hjU).1
        omega
    have he : U.filter (· ∉ A) = U.filter (· ∈ B) := by
      ext j
      simp only [mem_filter]
      refine and_congr_right fun hj => ⟨fun hn => ?_, fun hb' => ?_⟩
      · exact (mem_union.mp (hab.symm ▸ hU hj)).resolve_left hn
      · exact fun ha' => Finset.disjoint_left.mp hd ha' hb'
    rw [← card_filter_add_card_filter_not (s := U) (· ∈ A), he]
    exact Nat.add_le_add (atMostOne A (fun _ => sA)) (atMostOne B (fun _ => sB))

private theorem partition_correct (as : List ℕ) :
    fiveProcessorTaskSizeMakespanDec (bitEncode
      (instanceOf ((as.map (· * 2)).filter (· != 0)) as.sum)) = true ↔ PartitionFeasible as := by
  classical
  let ds := (as.map (· * 2)).filter (· != 0)
  have hp (d) (hd : d ∈ ds) : 0 < d :=
    Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hd).2)
  have hw : WellFormed (instanceOf ds as.sum) := by
    refine ⟨by simp [instanceOf, RCPSP.WellFormed], rfl, rfl, ?_⟩
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact ⟨hp d hd, (by decide : 1 ≤ 2), (by decide : 2 ≤ 5)⟩
  have hd : ds.sum = as.sum * 2 := by
    simp [ds, List.sum_map_mul_right]
  have hmap : (List.range ds.length).map (p ds) = ds := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      rw [List.getElem_map, List.getElem_range, p, List.getD_eq_getElem _ _ hj']
  have htotal : load ds (range ds.length) = ds.sum := by
    rw [load, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range, hmap]
  have hsub : (∃ a : List ℕ, a.Sublist ds ∧ a.sum = as.sum) ↔ PartitionFeasible as := by
    rw [feasible_iff_doubled_sublist]
    constructor
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha.trans List.filter_sublist, he⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨_, ha.filter (· != 0), by simpa using he⟩
  have hindex := List.exists_sublist_map_sum_eq_iff (List.range ds.length)
    List.nodup_range (p ds) as.sum
  rw [hmap] at hindex
  have total {A B : Finset ℕ} (hab : A ∪ B = range ds.length) (hj : Disjoint A B) :
      load ds A + load ds B = as.sum * 2 := by
    rw [← hd, ← htotal, ← hab]
    exact (sum_union hj).symm
  change fiveProcessorTaskSizeMakespanDec (bitEncode (instanceOf ds as.sum)) = true ↔ _
  rw [fiveProcessorTaskSizeMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw, feasible_iff_schedule, ← hsub, hindex]
  constructor
  · intro h
    obtain ⟨A, B, hab, hj, ha, hb⟩ := split_schedule h hp
    have hsum := total hab hj
    refine ⟨A, fun j hj' => ?_, by change load ds A = _; omega⟩
    exact List.mem_range.mpr (mem_range.mp (hab ▸ mem_union_left B hj'))
  · rintro ⟨A, hA, hsum⟩
    have hAr : A ⊆ range ds.length := fun j hj => mem_range.mpr (List.mem_range.mp (hA j hj))
    let B := (range ds.length).filter (· ∉ A)
    have hab : A ∪ B = range ds.length := by
      ext j
      simp only [B, mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun hj => hAr hj) And.left,
        fun hj => (em (j ∈ A)).imp_right (fun hn => ⟨hj, hn⟩)⟩
    have hj : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2 ha
    change load ds A = _ at hsum
    have hB := total hab hj
    exact schedule_of_split hab hj (by omega) (by omega)

/-- Reframe the positive number fields as a list of jobs, each with demand two. -/
private def jobBits : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b])
    (fun last => if last.isSome then delimit (false :: bitEncode (2 : ℕ)) else [])

private theorem jobBits_eq (ds : List ℕ) :
    jobBits (bitEncode ds) = bitEncode ((ds.filter (· != 0)).map fun d => (d, (2 : ℕ))) := by
  have frame (w : List Bool) :
      delimit (delimit w ++ bitEncode (2 : ℕ)) =
        w.flatMap (fun b => [true, true, true, b]) ++ delimit (false :: bitEncode (2 : ℕ)) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change true :: true :: true :: b :: delimit (delimit w ++ _) = _
      rw [ih]
      rfl
  induction ds with
  | nil => exact blocks_nil _ _ _
  | cons d ds ih =>
    rw [DenseSAT.Converter.bitEncode_cons, BinaryNatEncoding.bitEncode_nat, jobBits,
      blocks_frame, ← jobBits, ih]
    by_cases hd : d = 0
    · subst d
      rfl
    · simp only [List.filter_cons_of_pos (p := (· != 0)) (bne_iff_ne.mpr hd), List.map_cons,
        DenseSAT.Converter.bitEncode_cons]
      have hn : (encodeNat d).getLast?.isSome = true := by
        simp [Emit3.encodeNat_eq_nil, hd]
      rw [ite_eq_left hn, List.nil_append]
      change _ = delimit (delimit (encodeNat d) ++ bitEncode (2 : ℕ)) ++ _
      rw [frame]

private def encodeSchedule (x : List Bool) : List Bool :=
  delimit (jobBits (field false true x)) ++
    (delimit (bitEncode ([] : List (ℕ × ℕ))) ++ delimit (bitEncode (5 : ℕ))) ++
    field true false x

private theorem encodeSchedule_eq (ds : List ℕ) (D : ℕ) :
    encodeSchedule (encodeSS ds D) =
      bitEncode (instanceOf (ds.filter (· != 0)) D) := by
  have h : encodeSS ds D = delimit (bitEncode D) ++ bitEncode ds := by
    rw [← DenseSAT.Converter.bitEncode_cons]
    simp [encodeSS, DenseSAT.Converter.bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  rw [encodeSchedule, h, field_delimit, field_delimit]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, jobBits_eq,
    List.append_assoc]
  rfl

/-- **SAT reduces to FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Du and Leung (1989), as recorded in the Brucker-Knust
classification. -/
public theorem satDec_polyManyOneRed_fiveProcessorTaskSizeMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fiveProcessorTaskSizeMakespanDec
    := by
  have ht : IsPolyTime encodeSchedule :=
    polyAppend (polyAppend
      (((polyField false true).comp (polyBlocks _ _ _)).comp polyDelimit)
      (isPolyTime_const _)) (polyField true false)
  refine NPHard.of_polyManyOneRed subsetSumDec_npHard
    ⟨encodeSchedule ∘ reduceToSubsetSum ∘ reduceFromSubsetSum,
      (HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
        MembershipMachine.isPolyTime_reduceToSubsetSum).comp ht, ?_⟩ _
    SatVerifier.Machine.satDec_mem_NP
  intro x
  obtain ⟨as, he⟩ : ∃ as : List ℕ, reduceFromSubsetSum x = bitEncode as := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  rw [reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, he,
    reduceToSubsetSum, bitDecode_bitEncode, encodeSchedule_eq, Bool.eq_iff_iff]
  exact (partitionDec_bitEncode as).trans (partition_correct as).symm

end MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan
