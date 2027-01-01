/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to two-machine single-server scheduling with weighted late jobs

The reduction passes through binary PARTITION. A job's setup time and weight are the same,
and all jobs have a common due date. The server capacity bounds the total setup time of on-time
jobs, while the late-weight bound forces enough weight to be on time. A subset of the required
weight can run first, using the two machines alternately.

Hall, Potts and Sriskandarajah (2000), as recorded in the Brucker-Knust classification.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs

open Finset
open TwoMachineSingleServerUnitWeightedTardiness
  (TwoMachineSingleServerUnitInstance IsSingleServerSchedule)

private def instanceOf (xs : List ℕ) (d : ℕ) : TwoMachineSingleServerUnitInstance :=
  (xs.map (fun a => (a, a, d + 1)), d)

private lemma disjointSlots {a b c e : ℕ} (h : b ≤ c) :
    Disjoint (Finset.Ico a b) (Finset.Ico c e) := by
  exact Finset.disjoint_left.mpr fun i hi hj =>
    (not_lt_of_ge (h.trans (Finset.mem_Ico.mp hj).1)) (Finset.mem_Ico.mp hi).2

-- Order jobs by the key k. The prefix sums give setup starts, and prefix cardinalities
-- determine which of the two machines handles each job.
private lemma alternatingSchedule {n : ℕ} (s w k : Fin n → ℕ) (hk : Function.Injective k)
    (hs : ∀ j, s j ≤ w j) (hw : ∀ j, 0 < w j) :
    let before := fun j => univ.filter (fun i => k i < k j)
    let t := fun j => ∑ i ∈ before j, w i
    IsSingleServerSchedule 2 s (fun _ => 1) (fun j => ⟨(before j).card % 2, by omega⟩) t := by
  dsimp only
  let before := fun j : Fin n => univ.filter (fun i => k i < k j)
  let t := fun j => ∑ i ∈ before j, w i
  let μ := fun j => (⟨(before j).card % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  change IsSingleServerSchedule 2 s (fun _ => 1) μ t
  have precedes (j l : Fin n) (hjl : k j < k l) : insert j (before j) ⊆ before l := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [before, hjl]
    · exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans hjl⟩
  have step (j l : Fin n) (hjl : k j < k l) : t j + s j ≤ t l := by
    have hnj : j ∉ before j := by simp [before]
    have h := sum_le_sum_of_subset (f := w) (precedes j l hjl)
    rw [sum_insert hnj, add_comm] at h
    exact (Nat.add_le_add_left (hs j) (t j)).trans h
  have gap (j l : Fin n) (hjl : k j < k l) (hm : μ j = μ l) : t j + s j + 1 ≤ t l := by
    have hnj : j ∉ before j := by simp [before]
    have hsub := precedes j l hjl
    have hne : insert j (before j) ≠ before l := by
      intro he
      have hc := congrArg Finset.card he
      rw [card_insert_of_notMem hnj] at hc
      have hv : (before j).card % 2 = (before l).card % 2 := congrArg Fin.val hm
      omega
    obtain ⟨i, hi, hni⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub hne)
    have h := sum_le_sum_of_subset (f := w) (insert_subset hi hsub)
    rw [sum_insert hni, sum_insert hnj] at h
    have hp := hw i
    have hj := hs j
    change w i + (w j + t j) ≤ t l at h
    omega
  have order (j l : Fin n) (h : j ≠ l) : k j < k l ∨ k l < k j :=
    lt_or_gt_of_ne (fun e => h (hk e))
  exact ⟨fun j l h => (order j l h).elim
      (fun e => disjointSlots (step j l e))
      (fun e => (disjointSlots (step l j e)).symm),
    fun j l h hm => (order j l h).elim
      (fun e => disjointSlots (gap j l e hm))
      (fun e => (disjointSlots (gap l j e hm.symm)).symm)⟩

private lemma feasibleOfSelection {n d : ℕ} (a : Fin n → ℕ) (S : Finset (Fin n))
    (ht : ∑ j, a j = 2 * d) (hS : ∑ j ∈ S, a j = d) :
    ∃ μ : Fin n → Fin 2, ∃ t : Fin n → ℕ,
      IsSingleServerSchedule 2 a (fun _ => 1) μ t ∧
        (∑ j ∈ univ.filter (fun j => d + 1 < t j + a j + 1), a j) ≤ d := by
  let E := S.filter (fun j => 0 < a j)
  have hE : ∑ j ∈ E, a j = d := by
    rw [← hS]
    exact sum_filter_of_ne fun j _ h => Nat.pos_of_ne_zero h
  let k := fun j : Fin n => j.val + if j ∈ E then 0 else n
  have hk : Function.Injective k := by
    intro j l he
    apply Fin.ext
    have hj := j.isLt
    have hl := l.isLt
    by_cases je : j ∈ E <;> by_cases le : l ∈ E <;> simp [k, je, le] at he <;> omega
  let before := fun j : Fin n => univ.filter (fun i => k i < k j)
  let w := fun j => max 1 (a j)
  let t := fun j => ∑ i ∈ before j, w i
  refine ⟨fun j => ⟨(before j).card % 2, Nat.mod_lt _ (by decide)⟩, t,
    alternatingSchedule a w k hk (fun j => le_max_right 1 (a j))
      (fun j => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (a j))), ?_⟩
  have onTime (j : Fin n) (hj : j ∈ E) : t j + a j ≤ d := by
    have hsub : insert j (before j) ⊆ E := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hj
      · have hlt := (mem_filter.mp hi).2
        by_contra h
        have hlt' : i.val + n < j.val := by simpa [k, hj, h] using hlt
        omega
    have hw (i : Fin n) (hi : i ∈ E) : w i = a i :=
      max_eq_right (mem_filter.mp hi).2
    have hnot : j ∉ before j := by simp [before]
    have heq : ∑ i ∈ insert j (before j), w i = ∑ i ∈ insert j (before j), a i :=
      sum_congr rfl fun i hi => hw i (hsub hi)
    have h := sum_le_sum_of_subset (f := a) hsub
    rw [← heq, sum_insert hnot, hw j hj, hE] at h
    change a j + t j ≤ d at h
    omega
  have hsub : univ.filter (fun j => d + 1 < t j + a j + 1) ⊆ Eᶜ := by
    intro j hj
    apply mem_compl.mpr
    intro he
    have h := onTime j he
    have hl := (mem_filter.mp hj).2
    omega
  refine (sum_le_sum_of_subset (f := a) hsub).trans ?_
  have h := sum_compl_add_sum E a
  rw [ht, hE] at h
  omega

private lemma selectionOfFeasible {n d : ℕ} (a : Fin n → ℕ)
    (ht : ∑ j, a j = 2 * d) (μ : Fin n → Fin 2) (t : Fin n → ℕ)
    (hs : IsSingleServerSchedule 2 a (fun _ => 1) μ t)
    (hl : (∑ j ∈ univ.filter (fun j => d + 1 < t j + a j + 1), a j) ≤ d) :
    ∃ S : Finset (Fin n), ∑ j ∈ S, a j = d := by
  let L := univ.filter (fun j => d + 1 < t j + a j + 1)
  let E := Lᶜ
  let slots := fun j => Finset.Ico (t j) (t j + a j)
  have hdis : (E : Set (Fin n)).PairwiseDisjoint slots := fun j _ l _ h => hs.1 j l h
  have hsub : E.biUnion slots ⊆ range d := by
    intro i hi
    obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
    have he : ¬ d + 1 < t j + a j + 1 := by simpa [E, L] using hj
    have hb := (mem_Ico.mp hi).2
    exact mem_range.mpr (by omega)
  have hle : ∑ j ∈ E, a j ≤ d := by
    have h := card_le_card hsub
    simpa only [card_biUnion hdis, slots, Nat.card_Ico, Nat.add_sub_cancel_left, card_range] using h
  have he := sum_compl_add_sum L a
  rw [ht] at he
  change (∑ j ∈ E, a j) + (∑ j ∈ L, a j) = 2 * d at he
  change (∑ j ∈ L, a j) ≤ d at hl
  exact ⟨E, by omega⟩

private lemma feasible_iff (xs : List ℕ) (d : ℕ) (ht : xs.sum = 2 * d) :
    TwoMachineSingleServerUnitWeightedLateJobsFeasible (instanceOf xs d) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  have hsub := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  rw [hsub]
  let jobs := (instanceOf xs d).1
  let e : Fin jobs.length ≃ Fin xs.length :=
    finCongr (by simp only [jobs, instanceOf, List.length_map])
  let a := fun j : Fin jobs.length => xs.get (e j)
  have htotal : ∑ j, a j = 2 * d := by
    rw [← ht, ← Fin.sum_univ_getElem]
    exact Fintype.sum_equiv e _ _ (fun j => rfl)
  have haj (j : Fin jobs.length) : jobs.get j = (a j, a j, d + 1) := by
    change (xs.map (fun x => (x, x, d + 1)))[j.val] = _
    rw [List.getElem_map]
    rfl
  have hequiv :
      (∃ S : Finset (Fin jobs.length), ∑ j ∈ S, a j = d) ↔
        ∃ S : Finset (Fin xs.length), ∑ j ∈ S, xs.get j = d := by
    constructor
    · rintro ⟨S, hS⟩
      exact ⟨S.map e.toEmbedding, (sum_map S e.toEmbedding xs.get).trans hS⟩
    · rintro ⟨S, hS⟩
      refine ⟨S.map e.symm.toEmbedding, ?_⟩
      rw [sum_map]
      exact (sum_congr rfl (fun j _ => congrArg xs.get (e.apply_symm_apply j))).trans hS
  rw [← hequiv]
  unfold TwoMachineSingleServerUnitWeightedLateJobsFeasible
  change (∃ μ : Fin jobs.length → Fin 2, ∃ t : Fin jobs.length → ℕ,
      IsSingleServerSchedule 2 (fun j => (jobs.get j).1) (fun _ => 1) μ t ∧
      (∑ j ∈ univ.filter (fun j => (jobs.get j).2.2 < t j + (jobs.get j).1 + 1),
        (jobs.get j).2.1) ≤ d) ↔ _
  simp only [haj]
  constructor
  · rintro ⟨μ, t, hs, hl⟩
    exact selectionOfFeasible a htotal μ t hs hl
  · rintro ⟨S, hS⟩
    exact feasibleOfSelection a S htotal hS

open BitstringEncoding ComplexityTheory Partition Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst polyDecode polyEncode)

private def jobFrame (a due : List Bool) : List Bool :=
  delimit (delimit a ++ (delimit a ++ due))

-- The state contains the remaining weights, the completed jobs, and the common due date.
-- A padding suffix makes it possible to update the state at fixed width.
private def state (todo jobs due : List Bool) : List Bool :=
  delimit todo ++ (delimit jobs ++ delimit due)

private def jobsField (s : List Bool) : List Bool := firstFrame (afterFrame s)

private def writeJob (s : List Bool) : List Bool :=
  let todo := firstFrame s
  let due := firstFrame (afterFrame (afterFrame s))
  if todo.isEmpty then s else
    (state (afterFrame todo) (jobsField s ++ jobFrame (firstFrame todo) due) due ++ s).take s.length

private theorem polyJobsField : IsPolyTime jobsField :=
  polyAfterFrame.comp polyFirstFrame

private theorem polyWriteJob : IsPolyTime writeJob := by
  have hid : IsPolyTime (id : List Bool → List Bool) := polyDecode polyEncode
  have ha := polyFirstFrame.comp polyFirstFrame
  have hd := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj : IsPolyTime (fun s => jobFrame (firstFrame (firstFrame s))
      (firstFrame (afterFrame (afterFrame s)))) :=
    (polyPack ha (polyPack ha hd)).comp polyDelimit
  have hnew := polyPack (polyFirstFrame.comp polyAfterFrame)
    (polyPack (polyAppend polyJobsField hj) (polyPack hd hid))
  have hclip := (polyPair hnew (polySize Polynomial.X)).comp ZipXor.isPolyTime_zipWith_xor
  convert polyIte (polyFirstFrame.comp polyIsEmpty) hid hclip using 2 with s
  simp only [writeJob, state, jobFrame, Function.comp_apply, id, Polynomial.eval_X,
    List.append_assoc]
  split
  · rfl
  · apply List.ext_getElem
    · simp [List.length_zipWith, min_comm]
    · intro i _ _
      simp only [List.getElem_take, List.getElem_zipWith, List.getElem_replicate, Bool.xor_false]

private def roomFor (xs : List ℕ) (due : ℕ) : ℕ :=
  6 * (bitEncode xs).length + xs.length * (4 * (bitEncode due).length + 2)

private theorem writeJob_iterate (xs : List ℕ) (due : ℕ) (jobs pad : List Bool)
    (fuel : ℕ) (hf : xs.length ≤ fuel) (hp : roomFor xs due ≤ pad.length) :
    jobsField (writeJob^[fuel] (state (bitEncode xs) jobs (bitEncode due) ++ pad)) =
      jobs ++ bitEncode (xs.map fun a => (a, a, due)) := by
  induction fuel generalizing xs jobs pad with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst xs
    simp [jobsField, state, List.append_assoc, bitEncode_eq_flatMap]
  | succ fuel ih =>
    cases xs with
    | nil =>
      have hfixed : writeJob (state (bitEncode ([] : List ℕ)) jobs (bitEncode due) ++ pad) =
          state (bitEncode ([] : List ℕ)) jobs (bitEncode due) ++ pad := by
        simp [writeJob, state, List.append_assoc, bitEncode_eq_flatMap]
      rw [Function.iterate_fixed hfixed]
      simp [jobsField, state, List.append_assoc, bitEncode_eq_flatMap]
    | cons a xs =>
      let old := state (bitEncode (a :: xs)) jobs (bitEncode due) ++ pad
      let newJobs := jobs ++ jobFrame (bitEncode a) (bitEncode due)
      let next := state (bitEncode xs) newJobs (bitEncode due)
      have grows : next.length + roomFor xs due ≤ old.length := by
        simp only [old, next, newJobs, state, jobFrame, roomFor, bitEncode_cons, List.length_cons,
          List.length_append, length_delimit, Nat.succ_mul] at hp ⊢
        omega
      have moves : writeJob old = next ++ old.take (old.length - next.length) := by
        have nonempty : (delimit (bitEncode a) ++ bitEncode xs).isEmpty = false := by
          cases bitEncode a <;> simp [delimit]
        have raw : writeJob old = (next ++ old).take old.length := by
          simp only [writeJob, old, next, newJobs, jobsField, state, bitEncode_cons,
            List.append_assoc, firstFrame_delimit, afterFrame_delimit, nonempty, Bool.false_eq_true,
            ite_false]
        rw [raw, List.take_append, List.take_of_length_le (by omega)]
      rw [Function.iterate_succ_apply, moves]
      rw [ih xs newJobs (old.take (old.length - next.length)) (by simpa using hf)
        (by rw [List.length_take]; omega)]
      have hframe : jobFrame (bitEncode a) (bitEncode due) =
          delimit (bitEncode (a, a, due)) := rfl
      simp only [newJobs, hframe, List.map_cons, bitEncode_cons, List.append_assoc]

private def initialState (x : List Bool) : List Bool :=
  state (afterFrame x) [] (encodeNat (decodeNat (firstFrame x) + 1))

private def addPadding (s : List Bool) : List Bool :=
  s ++ List.replicate (6 * s.length + s.length * (4 * s.length + 2)) false

private def compileJobs (x : List Bool) : List Bool :=
  let s := addPadding (initialState x)
  delimit (jobsField (writeJob^[(bitEncode s).length + 1] s)) ++ firstFrame x

open Polynomial in
private theorem polyCompileJobs : IsPolyTime compileJobs := by
  have hid : IsPolyTime (id : List Bool → List Bool) := polyDecode polyEncode
  have hinit : IsPolyTime initialState := by
    convert polyPack polyAfterFrame (polyPack (polyConst [])
      ((polyEncodeAdd polyFirstFrame (polyConst (encodeNat 1))).comp polyDelimit)) using 2 with x
    simp only [initialState, state, Function.comp_apply, decode_encodeNat]
  have hpad : IsPolyTime addPadding := by
    convert polyAppend hid (polySize (C 6 * X + X * (C 4 * X + C 2))) using 2 with s
    simp only [addPadding, id_eq, eval_add, eval_mul, eval_C, eval_X]
  have hiter := polyWriteJob.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold writeJob
    dsimp only
    split
    · exact le_rfl
    · simp only [List.length_take]; omega
  exact polyPack (((hinit.comp hpad).comp hiter).comp polyJobsField) polyFirstFrame

private theorem compileJobs_encode (xs : List ℕ) (d : ℕ) :
    compileJobs (Cslib.Complexity.Karp.encodeSS xs d) = bitEncode (instanceOf xs d) := by
  have hx : Cslib.Complexity.Karp.encodeSS xs d = delimit (bitEncode d) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  let init := state (bitEncode xs) [] (bitEncode (d + 1))
  let pad := List.replicate (6 * init.length + init.length * (4 * init.length + 2)) false
  have hi : initialState (Cslib.Complexity.Karp.encodeSS xs d) = init := by
    rw [hx]
    simp [initialState, init, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  have hlen : xs.length ≤ (bitEncode xs).length := by
    rw [bitEncode_eq_flatMap]
    exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
  have ha : (bitEncode xs).length ≤ init.length := by
    simp only [init, state, List.length_append, length_delimit]
    omega
  have hd : (bitEncode (d + 1)).length ≤ init.length := by
    simp only [init, state, List.length_append, length_delimit]
    omega
  have hp : roomFor xs (d + 1) ≤ pad.length := by
    simp only [roomFor, pad, List.length_replicate]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (hlen.trans ha) (by omega))
  have hf : xs.length ≤ (bitEncode (init ++ pad)).length + 1 := by
    rw [length_bitEncode_bits, List.length_append]
    omega
  have hr := writeJob_iterate xs (d + 1) [] pad _ hf hp
  unfold compileJobs addPadding
  rw [hi]
  change delimit (jobsField (writeJob^[(bitEncode (init ++ pad)).length + 1] (init ++ pad))) ++
    firstFrame (Cslib.Complexity.Karp.encodeSS xs d) = _
  rw [hr, hx, firstFrame_delimit, List.nil_append]
  rfl

private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then compileJobs (reduceToSubsetSum x) else []

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat id (polyDecode polyEncode))
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyCompileJobs) (polyConst [])

private theorem partition_correct (x : List Bool) :
    partitionDec x = twoMachineSingleServerUnitWeightedLateJobsDec (reduce x) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hn : twoMachineSingleServerUnitWeightedLateJobsDec [] = false := rfl
    simp [partitionDec, reduce, hx, hn]
  | some xs =>
    have hsum : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, reduce, reduceToSubsetSum, hx, Option.isSome_some, ite_true,
      compileJobs_encode, twoMachineSingleServerUnitWeightedLateJobsDec, bitDecode_bitEncode,
      decide_eq_true_eq, feasible_iff _ _ hsum, feasible_iff_doubled_sublist]

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, weighted
number of late jobs (`P2;S1|p_i=1|Σw_iU_i`).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hall, Potts and Sriskandarajah (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_twoMachineSingleServerUnitWeightedLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineSingleServerUnitWeightedLateJobsDec
    := by
  exact (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, partition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs
