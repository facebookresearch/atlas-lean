/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to two-machine multipurpose scheduling with chains

`satDec_polyManyOneRed_multipurposeParallelTwoMachinesChainsMakespan` uses positive binary
processing times, two eligible machines for each job, and an empty precedence relation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan

section Helpers

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIsEmpty polyIte)

private def job (a : ℕ) : List (ℕ × List ℕ) := [(a, [1, 2])]

private def instanceOf (as : List ℕ) (b : ℕ) :
    MultipurposeParallelTwoMachinesChainsMakespanInstance :=
  ((2, as.map job, b), [])

private theorem noPrec {n : ℕ} {j k : Fin n} :
    ¬ Relation.TransGen (Prec []) j k := by
  intro h
  cases h with
  | single h => simp [Prec] at h
  | tail _ h => simp [Prec] at h

private theorem wellFormed_instanceOf (as : List ℕ) (b : ℕ) (hp : ∀ a ∈ as, 0 < a) :
    WellFormed (instanceOf as b) := by
  refine ⟨?_, ?_, ⟨by simp [instanceOf], fun _ => noPrec⟩, ?_⟩
  · simp [MPMWellFormed, instanceOf, job]
  · simpa [instanceOf, job] using hp
  · exact ⟨fun _ _ _ h _ => (noPrec h.1).elim, fun _ _ _ h _ => (noPrec h.1).elim⟩

private def jobIndex {as : List ℕ} {b : ℕ} (t : Operation (instanceOf as b).1) :
    Fin as.length :=
  ⟨t.1.val, by simpa [instanceOf] using t.1.isLt⟩

private theorem jobIndex_length {as : List ℕ} {b : ℕ}
    (j : Fin (instanceOf as b).1.2.1.length) :
    ((instanceOf as b).1.2.1.get j).length = 1 := by
  change ((as.map job)[j.val]).length = 1
  rw [List.getElem_map]
  rfl

private def op {as : List ℕ} {b : ℕ} (j : Fin as.length) :
    Operation (instanceOf as b).1 :=
  ⟨⟨j.val, by simp [instanceOf]⟩, ⟨0, by rw [jobIndex_length]; decide⟩⟩

private theorem jobIndex_op {as : List ℕ} {b : ℕ} (j : Fin as.length) :
    jobIndex (op (b := b) j) = j := rfl

private theorem op_jobIndex {as : List ℕ} {b : ℕ} (t : Operation (instanceOf as b).1) :
    op (jobIndex t) = t := by
  rcases t with ⟨j, k⟩
  have hk : k.val < 1 := k.isLt.trans_le (le_of_eq (jobIndex_length j))
  apply congrArg (Sigma.mk j)
  exact Fin.ext (by change 0 = k.val; omega)

private theorem opLength_instanceOf {as : List ℕ} {b : ℕ}
    (t : Operation (instanceOf as b).1) :
    opLength (instanceOf as b).1 t = as[jobIndex t] := by
  have hk : t.2.val < 1 := t.2.isLt.trans_le (le_of_eq (jobIndex_length t.1))
  have hzero : t.2.val = 0 := by omega
  simp [opLength, instanceOf, List.get_eq_getElem, jobIndex, job, hzero]

private theorem eligible_instanceOf {as : List ℕ} {b : ℕ}
    (t : Operation (instanceOf as b).1) : eligible (instanceOf as b).1 t = [1, 2] := by
  have hk : t.2.val < 1 := t.2.isLt.trans_le (le_of_eq (jobIndex_length t.1))
  have hzero : t.2.val = 0 := by omega
  simp [eligible, instanceOf, List.get_eq_getElem, job, hzero]

open scoped BigOperators

-- A mask chooses occurrences by their indices, so equal processing times may be split.
private theorem sublist_sum_iff (as : List ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist as ∧ s.sum = b) ↔
      ∃ m : Fin as.length → Bool, (∑ j, if m j then as[j] else 0) = b := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    induction hs with
    | slnil => exact ⟨Fin.elim0, by simp⟩
    | cons a _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨Fin.cons false m, by simpa [Fin.sum_univ_succ] using hm⟩
    | cons_cons a _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨Fin.cons true m, by simpa [Fin.sum_univ_succ] using congrArg (a + ·) hm⟩
  · rintro ⟨m, rfl⟩
    induction as with
    | nil => exact ⟨[], .slnil, by simp⟩
    | cons a as ih =>
      obtain ⟨s, hs, he⟩ := ih (fun j => m j.succ)
      cases h : m 0
      · exact ⟨s, hs.cons a, by simpa [Fin.sum_univ_succ, h] using he⟩
      · exact ⟨a :: s, hs.cons_cons a, by simpa [Fin.sum_univ_succ, h] using congrArg (a + ·) he⟩

private theorem sum_weights (as : List ℕ) : (∑ j : Fin as.length, as[j]) = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp [Fin.sum_univ_succ]

private theorem filter_sum {as : List ℕ} (m : Fin as.length → Bool) (c : Bool) :
    (∑ j ∈ Finset.univ.filter (fun j => m j = c), as[j]) =
      ∑ j, if m j = c then as[j] else 0 := by
  rw [Finset.sum_filter]

private theorem both_loads {as : List ℕ} (m : Fin as.length → Bool) :
    (∑ j ∈ Finset.univ.filter (fun j => m j = true), as[j]) +
      (∑ j ∈ Finset.univ.filter (fun j => m j = false), as[j]) = as.sum := by
  rw [filter_sum, filter_sum, ← Finset.sum_add_distrib, ← sum_weights]
  congr 1
  funext j
  cases m j <;> simp

-- The machine load is the cardinality of the union of its disjoint time intervals.
private theorem load_le {ι : Type} (idx : Finset ι)
    (p t : ι → ℕ) (b : ℕ) (hend : ∀ j ∈ idx, t j + p j ≤ b)
    (hdisj : ∀ j ∈ idx, ∀ k ∈ idx, j ≠ k →
      t j + p j ≤ t k ∨ t k + p k ≤ t j) :
    idx.sum p ≤ b := by
  classical
  let slots (j : ι) := Finset.Ico (t j) (t j + p j)
  have hd : (idx : Set ι).PairwiseDisjoint slots := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    have h₁ := Finset.mem_Ico.mp hz₁
    have h₂ := Finset.mem_Ico.mp hz₂
    rcases hdisj j hj k hk hne with h | h <;> omega
  have hs : idx.biUnion slots ⊆ Finset.range b := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hz).2.trans_le (hend j hj))
  simpa [Finset.card_biUnion hd, slots] using Finset.card_le_card hs

private theorem feasible_to_sublist {as : List ℕ} {b : ℕ} (ht : as.sum = 2 * b)
    (hp : ∀ a ∈ as, 0 < a)
    (h : MultipurposeParallelTwoMachinesChainsMakespanFeasible (instanceOf as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨a, σ, ⟨ha, hsep, _⟩, _, hb⟩ := h
  let m (j : Fin as.length) : Bool := decide (a (op j) = 1)
  have ham (j : Fin as.length) : a (op j) = if m j then 1 else 2 := by
    have hh := ha (op j)
    simp only [eligible_instanceOf, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with hh | hh <;> simp [m, hh]
  have hc (c : Bool) : (∑ j ∈ Finset.univ.filter (fun j => m j = c), as[j]) ≤ b := by
    apply load_le _ _ (fun j => σ (op j)) b
    · intro j _
      have hj := hb (op j)
      rw [opLength_instanceOf] at hj
      exact hj
    · intro j hj k hk hjk
      have hmj := (Finset.mem_filter.mp hj).2
      have hmk := (Finset.mem_filter.mp hk).2
      have he : a (op j) = a (op k) := by rw [ham j, ham k, hmj, hmk]
      have hn : op (b := b) j ≠ op k := fun e => hjk (by
        simpa only [jobIndex_op] using congrArg jobIndex e)
      have hpos (i : Fin as.length) : 0 < opLength (instanceOf as b).1 (op i) := by
        rw [opLength_instanceOf]
        change 0 < as[i.val]
        exact hp _ (List.getElem_mem i.isLt)
      simpa [opLength_instanceOf, jobIndex_op] using
        hsep (op j) (op k) hn he (hpos j) (hpos k)
  have hleft := hc true
  have hright := hc false
  have htot := both_loads m
  have he : (∑ j ∈ Finset.univ.filter (fun j => m j = true), as[j]) = b := by omega
  rw [filter_sum] at he
  exact (sublist_sum_iff as b).mpr ⟨m, by simpa using he⟩

private theorem sublist_to_feasible {as : List ℕ} {b : ℕ} (ht : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    MultipurposeParallelTwoMachinesChainsMakespanFeasible (instanceOf as b) := by
  obtain ⟨m, hm⟩ := (sublist_sum_iff as b).mp h
  let all (c : Bool) := Finset.univ.filter (fun j => m j = c)
  have hb (c : Bool) : (all c).sum (fun j => as[j]) = b := by
    have hl : (all true).sum (fun j => as[j]) = b := by
      change (∑ j ∈ Finset.univ.filter (fun j => m j = true), as[j]) = b
      rw [Finset.sum_filter]
      exact hm
    have hr : (all true).sum (fun j => as[j]) + (all false).sum (fun j => as[j]) = as.sum :=
      both_loads m
    cases c
    · omega
    · exact hl
  let prev (j : Fin as.length) := (all (m j)).filter (· < j)
  let start (j : Fin as.length) := (prev j).sum (fun k => as[k])
  have hstart (j : Fin as.length) : start j + as[j] =
      (insert j (prev j)).sum (fun k => as[k]) := by
    rw [Finset.sum_insert (by simp [prev]), Nat.add_comm]
  have hseq {j k : Fin as.length} (hjk : j < k) (he : m j = m k) :
      start j + as[j] ≤ start k := by
    rw [hstart]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [prev, all, he, hjk]
    · obtain ⟨hi, hij⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨he ▸ hi, hij.trans hjk⟩
  have hend (j : Fin as.length) : start j + as[j] ≤ b := by
    rw [hstart]
    apply le_trans _ (le_of_eq (hb (m j)))
    apply Finset.sum_le_sum_of_subset
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [all]
    · exact (Finset.mem_filter.mp hi).1
  refine ⟨fun t => if m (jobIndex t) then 1 else 2, fun t => start (jobIndex t), ⟨?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro t
    rw [eligible_instanceOf]
    cases m (jobIndex t) <;> simp
  · intro t u hne ha _ _
    have hne' : jobIndex t ≠ jobIndex u := fun he => hne (by
      simpa only [op_jobIndex] using congrArg (op (b := b)) he)
    have he : m (jobIndex t) = m (jobIndex u) := by
      cases h₁ : m (jobIndex t) <;> cases h₂ : m (jobIndex u) <;> simp_all
    simp only [opLength_instanceOf]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Or.inl (hseq hlt he)
    · exact Or.inr (hseq hgt he.symm)
  · intro j k k' h
    have hk : k'.val < 1 := k'.isLt.trans_le (le_of_eq (jobIndex_length j))
    omega
  · intro t u h
    simp [instanceOf, Prec] at h
  · intro t
    change start (jobIndex t) + opLength (instanceOf as b).1 t ≤ b
    rw [opLength_instanceOf]
    exact hend (jobIndex t)

private def positive (as : List ℕ) : List ℕ := as.filter (· != 0)

private theorem positive_sum (as : List ℕ) : (positive as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [positive] at ih ⊢

private theorem positive_sublist (as : List ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist (positive as) ∧ s.sum = b) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨positive s, hs.filter _, (positive_sum s).trans he⟩

private def jobFrame (p : List Bool) : List Bool :=
  delimit (delimit (delimit p ++ bitEncode ([1, 2] : List ℕ)))

private def jobChunk (b : Bool) : List Bool :=
  [true, true, true, true, true, true, true, b]

private theorem jobFrame_eq (p : List Bool) :
    jobFrame p = p.flatMap jobChunk ++ jobFrame [] := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simpa only [jobFrame, delimit, List.cons_append, List.flatMap_cons, jobChunk, List.nil_append]
      using congrArg (jobChunk b ++ ·) ih

private def emitJobs : List Bool → List Bool :=
  blocks [] jobChunk (fun last => if last.isSome then jobFrame [] else [])

private theorem emitJobs_encode (as : List ℕ) :
    emitJobs (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode ((positive as).map job) := by
  induction as with
  | nil =>
    change emitJobs [] = []
    simp [emitJobs]
  | cons a as ih =>
    have h :=
      blocks_frame [] jobChunk (fun last => if last.isSome then jobFrame [] else [])
        (encodeNat a) (as.flatMap fun a => delimit (encodeNat a))
    change emitJobs _ = [] ++ (encodeNat a).flatMap jobChunk ++
      (if (encodeNat a).getLast?.isSome then jobFrame [] else []) ++ emitJobs _ at h
    rw [List.nil_append] at h
    rw [List.flatMap_cons, h, ih]
    by_cases ha : a = 0
    · subst a
      simp [positive, show encodeNat 0 = [] from rfl]
    · have hn : encodeNat a ≠ [] := by
        intro he
        have hz : bitEncode a = bitEncode (0 : ℕ) := he
        have hd := congrArg (bitDecode (α := ℕ)) hz
        exact ha (by simpa only [bitDecode_bitEncode, Option.some.injEq] using hd)
      have hs : (encodeNat a).getLast?.isSome = true := by simpa using hn
      simp only [hs, ↓reduceIte]
      rw [← jobFrame_eq]
      have hpos : positive (a :: as) = a :: positive as := by simp [positive, ha]
      rw [hpos]
      have hj : delimit (bitEncode (job a)) = jobFrame (encodeNat a) := by
        change delimit (delimit (delimit (bitEncode a) ++ bitEncode ([1, 2] : List ℕ)) ++ []) =
          jobFrame (encodeNat a)
        rw [List.append_nil, BinaryNatEncoding.bitEncode_nat, jobFrame]
      change jobFrame (encodeNat a) ++ bitEncode ((positive as).map job) =
        delimit (bitEncode (job a)) ++ bitEncode ((positive as).map job)
      rw [hj]

private def targetBits : List Bool → List Bool := field true false

private def itemBits : List Bool → List Bool := field false true

private def assemble (x : List Bool) : List Bool :=
  delimit (delimit (bitEncode (2 : ℕ)) ++ delimit (emitJobs (itemBits x)) ++ targetBits x)

-- The auxiliary PARTITION map uses an empty item stream and a nonzero target to signal rejection.
private def convert (x : List Bool) : List Bool :=
  if (itemBits x).isEmpty then
    if (targetBits x).isEmpty then assemble x else []
  else assemble x

private theorem targetBits_encode (as : List ℕ) (b : ℕ) :
    targetBits (encodeSS as b) = encodeNat b := by
  rw [targetBits, encodeSS, field_delimit]
  simp

private theorem itemBits_encode (as : List ℕ) (b : ℕ) :
    itemBits (encodeSS as b) = as.flatMap (fun a => delimit (encodeNat a)) := by
  rw [itemBits, encodeSS, field_delimit]
  rfl

private theorem assemble_encode (as : List ℕ) (b : ℕ) :
    assemble (encodeSS as b) = bitEncode (instanceOf (positive as) b) := by
  rw [assemble, targetBits_encode, itemBits_encode, emitJobs_encode]
  change delimit (_ ++ _ ++ _) =
    delimit (delimit (bitEncode (2 : ℕ)) ++
      (delimit (bitEncode ((positive as).map job)) ++ encodeNat b)) ++ []
  rw [List.append_assoc, List.append_nil]

private theorem convert_encode (as : List ℕ) :
    convert (encodeSS (as.map (· * 2)) as.sum) =
      bitEncode (instanceOf (positive (as.map (· * 2))) as.sum) := by
  rw [← assemble_encode, convert, itemBits_encode, targetBits_encode]
  cases as with
  | nil => rfl
  | cons a as =>
    simp only [List.map_cons, List.flatMap_cons]
    cases encodeNat (a * 2) <;> rfl

private theorem poly_const (y : List Bool) : IsPolyTime (fun _ : List Bool => y) := by
  have h (x : List Bool) : scan (fun (_ : Unit) _ => ((), [])) (fun _ => y) () x = y := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  simpa only [show scan (fun (_ : Unit) _ => ((), [])) (fun _ => y) () =
    fun _ => y from funext h] using (polyScan (fun (_ : Unit) _ => ((), [])) (fun _ => y) ())

private theorem poly_convert : IsPolyTime convert := by
  have hi : IsPolyTime itemBits := polyField false true
  have ht : IsPolyTime targetBits := polyField true false
  have hj : IsPolyTime emitJobs := polyBlocks _ _ _
  have ha : IsPolyTime assemble :=
    (polyAppend (polyAppend (poly_const _) ((hi.comp hj).comp polyDelimit)) ht).comp
      polyDelimit
  exact polyIte (hi.comp polyIsEmpty) (polyIte (ht.comp polyIsEmpty) ha (poly_const [])) ha

private def reduce (x : List Bool) : List Bool := convert (Partition.reduceToSubsetSum x)

private theorem poly_reduce : IsPolyTime reduce :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_convert

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = multipurposeParallelTwoMachinesChainsMakespanDec (reduce x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    rw [Partition.partitionDec, hd]
    change false = multipurposeParallelTwoMachinesChainsMakespanDec
      (convert (Partition.reduceToSubsetSum x))
    rw [Partition.reduceToSubsetSum, hd]
    change false = multipurposeParallelTwoMachinesChainsMakespanDec (convert (encodeSS [] 1))
    rw [convert, itemBits_encode, targetBits_encode]
    rfl
  | some as =>
    simp only [reduce, Partition.reduceToSubsetSum, hd, convert_encode, Partition.partitionDec,
      multipurposeParallelTwoMachinesChainsMakespanDec, bitDecode_bitEncode]
    let ws := positive (as.map (· * 2))
    have hp : ∀ a ∈ ws, 0 < a := by
      intro a ha
      have hn := (List.mem_filter.mp ha).2
      exact Nat.pos_of_ne_zero (by simpa using hn)
    have ht : ws.sum = 2 * as.sum := by
      rw [positive_sum]
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [show positive (as.map (· * 2)) = ws from rfl, and_iff_right (wellFormed_instanceOf _ _ hp),
      Partition.feasible_iff_doubled_sublist, ← positive_sublist]
    exact ⟨sublist_to_feasible ht, feasible_to_sublist ht hp⟩

end Helpers

/-- **SAT reduces to `PMPM2|chains|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Du, Leung and Young (1991), via the case `μᵢ = {M₁, M₂}`;
Brucker (2007), Table 5.3. -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesChainsMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesChainsMakespanDec
    := by
  have hsat := Partition.partition_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact hsat.trans ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan
