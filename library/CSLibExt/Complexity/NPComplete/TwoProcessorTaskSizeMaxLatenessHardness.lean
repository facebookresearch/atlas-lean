/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to two-processor scheduling with task sizes and maximum lateness

We use the reduction from SUBSET-SUM to PARTITION, whose output list is always nonempty.
For each entry `a` create a size-one task of duration `2 * a` and due date zero. Set the
lateness bound to the sum of the original list. Thus the two processors together have exactly
as much time as the tasks need, and a feasible schedule splits the work evenly. Doubling the
durations avoids rounding the deadline when the sum is odd.

The PARTITION membership map already computes the doubled entries and the sum in binary.
Only a finite-state change of framing is needed to encode the scheduling instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Splitting the work by task index -/

private theorem schedule_iff (jobs : List (ℕ × ℕ × ℕ)) (D : ℕ)
    (hjob : ∀ j : Fin jobs.length, (jobs.get j).2 = (1, 0))
    (htotal : ∑ j, (jobs.get j).1 = D * 2) :
    TwoProcessorTaskSizeMaxLatenessFeasible (jobs, D, 0) ↔
      ∃ A : Finset (Fin jobs.length), ∑ j ∈ A, (jobs.get j).1 = D := by
  let p := fun j => (jobs.get j).1
  simp only [TwoProcessorTaskSizeMaxLatenessFeasible, hjob, Nat.add_zero, Nat.zero_add]
  constructor
  · rintro ⟨S, π, hcard, hsep, hend⟩
    choose c hc using fun j => Finset.card_eq_one.mp (hcard j)
    -- On a single processor, count occupied time slots, including no slots for zero jobs.
    let slots := fun j => Finset.Ico (S j) (S j + p j)
    have bound (B : Finset (Fin jobs.length)) (k : Fin 2) (hk : ∀ j ∈ B, c j = k) :
        ∑ j ∈ B, p j ≤ D := by
      have hd : (B : Set _).PairwiseDisjoint slots := by
        intro i hi j hj hij
        apply hsep i j hij
        simp [hc, hk i hi, hk j hj]
      have hsub : B.biUnion slots ⊆ Finset.range D := by
        intro t ht
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp ht
        exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (hend j))
      have h := Finset.card_le_card hsub
      rw [Finset.card_biUnion hd] at h
      simpa [slots] using h
    let A := Finset.univ.filter fun j => c j = 0
    have h₀ := bound A 0 fun j hj => (Finset.mem_filter.mp hj).2
    have h₁ := bound Aᶜ 1 fun j hj => by
      have h : c j ≠ 0 := by simpa [A] using hj
      omega
    have he := Finset.sum_add_sum_compl A p
    rw [show ∑ j, p j = D * 2 from htotal] at he
    exact ⟨A, show ∑ j ∈ A, p j = D by omega⟩
  · rintro ⟨A, hA⟩
    -- Each side runs in index order, starting at zero.
    let side := fun j => if j ∈ A then A else Aᶜ
    let c := fun j => if j ∈ A then (0 : Fin 2) else 1
    let earlier := fun j => (side j).filter (· < j)
    let S := fun j => ∑ i ∈ earlier j, p i
    have finish (j) (B : Finset (Fin jobs.length)) (hj : j ∈ B) (hb : earlier j ⊆ B) :
        S j + p j ≤ ∑ i ∈ B, p i := by
      rw [← Finset.add_sum_erase B p hj, add_comm]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun i hi =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne, hb hi⟩) _
    have mem_side (j) : j ∈ side j := by
      by_cases hj : j ∈ A <;> simp [side, hj]
    have before (i j) (hij : i < j) (he : side i = side j) : S i + p i ≤ S j := by
      apply finish i (earlier j)
      · exact Finset.mem_filter.mpr ⟨he ▸ mem_side i, hij⟩
      · intro t ht
        obtain ⟨ht, hti⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨he ▸ ht, hti.trans hij⟩
    refine ⟨S, fun j => {c j}, by simp, ?_, ?_⟩
    · intro i j hij hshare
      have he : side i = side j := by
        by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
          simp [side, c, hi, hj] at hshare ⊢
      refine Finset.disjoint_left.mpr fun t hi hj => ?_
      obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp hi
      obtain ⟨hj, hj'⟩ := Finset.mem_Ico.mp hj
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hi'.trans_le (before i j h he)).not_ge hj
      · exact (hj'.trans_le (before j i h he.symm)).not_ge hi
    · intro j
      have hcompl := Finset.sum_add_sum_compl A p
      change ∑ j ∈ A, p j = D at hA
      rw [hA, show ∑ j, p j = D * 2 from htotal] at hcompl
      apply (finish j (side j) (mem_side j) (Finset.filter_subset _ _)).trans
      unfold side
      split <;> omega

private def job (a : ℕ) : ℕ × ℕ × ℕ := (a, 1, 0)

private theorem schedule_doubled (as : List ℕ) (hne : as ≠ []) :
    twoProcessorTaskSizeMaxLatenessDec (bitEncode ((as.map (· * 2)).map job, as.sum, (0 : ℕ))) =
      true ↔ Partition.PartitionFeasible as := by
  classical
  let jobs := (as.map (· * 2)).map job
  have hw : WellFormed (jobs, as.sum, 0) := by simp [WellFormed, jobs, job, hne]
  have hf : (List.finRange jobs.length).map (fun j => (jobs.get j).1) = as.map (· * 2) := by
    change (List.finRange jobs.length).map (Prod.fst ∘ jobs.get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [jobs, job, Function.comp_def]
  have ht : ∑ j, (jobs.get j).1 = as.sum * 2 := by
    rw [← List.sum_ofFn, List.ofFn_eq_map, hf]
    simpa using List.sum_map_mul_right as id 2
  have hj : ∀ j : Fin jobs.length, (jobs.get j).2 = (1, 0) := by simp [jobs, job]
  have hs := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange jobs.length)
    (fun j => (jobs.get j).1) as.sum
  rw [hf] at hs
  unfold twoProcessorTaskSizeMaxLatenessDec
  rw [bitDecode_bitEncode, Partition.feasible_iff_doubled_sublist, hs]
  change decide (WellFormed (jobs, as.sum, 0) ∧
    TwoProcessorTaskSizeMaxLatenessFeasible (jobs, as.sum, 0)) = true ↔ _
  simp [hw, schedule_iff jobs as.sum hj ht]

/-! ### Reframing the output of the PARTITION membership map -/

-- Each duration gains a second frame (the task). Close its inner frame, then write the
-- size and due date before closing the task frame.
private def writeJobs := blocks [] (fun b => [true, true, true, b])
  (fun _ => delimit (false :: bitEncode ((1 : ℕ), (0 : ℕ))))

private theorem writeJobs_eq (as : List ℕ) :
    writeJobs (as.flatMap fun a => delimit (encodeNat a)) = bitEncode (as.map job) := by
  induction as with
  | nil => exact blocks_nil _ _ _
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_cons]
    change blocks _ _ _ _ = delimit (delimit (encodeNat a) ++ bitEncode ((1 : ℕ), (0 : ℕ))) ++
      bitEncode (as.map job)
    unfold writeJobs at ih
    rw [blocks_frame, ih]
    simp [DenseSAT.Converter.delimit_eq, List.flatMap_append, List.flatMap_assoc]

-- The sum becomes the positive component of the bound; the negative component is zero,
-- whose binary payload is empty.
private def reframe (x : List Bool) : List Bool :=
  delimit (writeJobs (field false true x)) ++ delimit (field true false x)

private theorem poly_reframe : IsPolyTime reframe :=
  polyAppend (((polyField false true).comp (polyBlocks _ _ _)).comp polyDelimit)
    ((polyField true false).comp polyDelimit)

private theorem reframe_eq (as : List ℕ) (d : ℕ) :
    reframe (Karp.encodeSS as d) = bitEncode (as.map job, d, (0 : ℕ)) := by
  simp only [reframe, Karp.encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, writeJobs_eq]
  change _ = delimit (bitEncode (as.map job)) ++ (delimit (encodeNat d) ++ [])
  rw [List.append_nil]

private def reduce (x : List Bool) : List Bool :=
  reframe (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))

private theorem reduce_correct (x : List Bool) :
    Karp.subsetSumDec x = twoProcessorTaskSizeMaxLatenessDec (reduce x) := by
  -- Even a malformed SUBSET-SUM input produces a nonempty PARTITION list: `[1]`.
  obtain ⟨as, hne, henc⟩ : ∃ as : List ℕ, as ≠ [] ∧
      Partition.reduceFromSubsetSum x = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    cases Karp.SSVerify.decodeSS x with
    | none => exact ⟨[1], by simp, rfl⟩
    | some p => exact ⟨Partition.fromSubsetSum p.1 p.2, by simp [Partition.fromSubsetSum], rfl⟩
  rw [Partition.reduceFromSubsetSum_correct, reduce, henc, Partition.reduceToSubsetSum,
    bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simpa only [reframe_eq] using (schedule_doubled as hne).symm

/-- **SAT reduces to ONE- AND TWO-PROCESSOR TASKS ON TWO PROCESSORS, maximum lateness
(`P2|size_i|Lmax`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Lee and Cai (1999), Appendix, as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_twoProcessorTaskSizeMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorTaskSizeMaxLatenessDec := by
  obtain ⟨f, hf, he⟩ := Karp.subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  have hr : IsPolyTime reduce :=
    (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp poly_reframe
  exact ⟨reduce ∘ f, hf.comp hr, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeMaxLateness
