/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopSchedulingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to JOB-SHOP SCHEDULING

We use the two windows from the three-machine flow-shop reduction, but reserve a full unit
of time between them. A job of lengths `b, 1, b` on processors `2, 1, 3` fills the deadline
`2 * b + 1`, forcing the middle task to start at `b`. The other jobs each have one task on
processor 1. We discard zero weights before making those jobs: disjoint positive-length
operations have distinct start times, as the job-shop model requires.

Here `b` is the sum of the PARTITION input, and the item lengths are twice the input weights.
The PARTITION-to-SUBSET-SUM machine already computes these numbers in binary. Inputs that
fail the PARTITION decoder map to the empty bit string, which cannot encode a job shop.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

open BitstringEncoding

/-- A three-processor instance with deadline `2 * b + 1`. A job of lengths `b, 1, b`
on processors `2, 1, 3` leaves two windows of length `b` on processor 1. Each entry of
`as` gives the length of a separate one-task job on processor 1. -/
@[expose] public def twoWindowShop (as : List ℕ) (b : ℕ) : JobShopSchedulingInstance :=
  (3, [(b, 2), (1, 1), (b, 3)] :: as.map (fun a => [(a, 1)]), 2 * b + 1)

private theorem twoWindowShop_wellFormed (as : List ℕ) (b : ℕ) :
    WellFormed (twoWindowShop as b) := by
  suffices ∀ a p : ℕ, a = b ∧ p = 2 ∨ a = 1 ∧ p = 1 ∨ a = b ∧ p = 3 →
      1 ≤ p ∧ p ≤ 3 by simpa [WellFormed, twoWindowShop, List.isChain_cons_cons] using this
  intros
  omega

section Schedule

variable {as : List ℕ} {b : ℕ}

private def bar (as : List ℕ) (b : ℕ) (k : Fin 3) : Task (twoWindowShop as b) :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, k⟩

private def row (b : ℕ) {j : ℕ} (hj : j < as.length) : Fin (twoWindowShop as b).2.1.length :=
  ⟨j + 1, by simpa [twoWindowShop] using hj⟩

private theorem row_eq (b : ℕ) {j : ℕ} (hj : j < as.length) :
    (twoWindowShop as b).2.1.get (row b hj) = [(as.getD j 0, 1)] := by
  simp only [twoWindowShop, row, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
    List.getD_eq_getElem _ _ hj]

private def item (b : ℕ) {j : ℕ} (hj : j < as.length) : Task (twoWindowShop as b) :=
  ⟨row b hj, ⟨0, by rw [row_eq]; exact Nat.zero_lt_one⟩⟩

private theorem item_data (b : ℕ) {j : ℕ} (hj : j < as.length) :
    taskProcessor (twoWindowShop as b) (item b hj) = 1 ∧
      taskLength (twoWindowShop as b) (item b hj) = as.getD j 0 := by
  simp only [taskLength, taskProcessor, item, ← List.getD_eq_get _ (0, 0), row_eq]
  exact ⟨rfl, rfl⟩

private theorem task_cases (x : Task (twoWindowShop as b)) :
    x = bar as b 0 ∨ x = bar as b 1 ∨ x = bar as b 2 ∨
      ∃ j, ∃ hj : j < as.length, x = item b hj := by
  obtain ⟨⟨_ | j, h⟩, k⟩ := x
  · change Fin 3 at k
    fin_cases k
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  · have hj : j < as.length := by simpa [twoWindowShop] using h
    have hlen : ((twoWindowShop as b).2.1.get (row b hj)).length = 1 := by rw [row_eq]; rfl
    have hk : k.val < 1 := k.isLt.trans_eq hlen
    refine .inr (.inr (.inr ⟨j, hj, Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩))
    change k.val = 0
    omega

private theorem extract (hsum : as.sum = 2 * b)
    (h : JobShopSchedulingFeasible (twoWindowShop as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨σ, hinj, hmach, hchain, hend⟩ := h
  have hsep (x y : Task (twoWindowShop as b)) (hne : x.1.val ≠ y.1.val)
      (hp : taskProcessor _ x = taskProcessor _ y) :
      σ x + taskLength _ x ≤ σ y ∨ σ y + taskLength _ y ≤ σ x := by
    rcases lt_trichotomy (σ x) (σ y) with hlt | he | hgt
    · exact .inl (hmach y x hp.symm hlt)
    · exact (hne (congrArg (fun t : Task (twoWindowShop as b) => t.1.val) (hinj x y hp he))).elim
    · exact .inr (hmach x y hp hgt)
  have hmid : σ (bar as b 1) = b := by
    have h₀ : σ (bar as b 0) + b ≤ σ (bar as b 1) :=
      hchain (bar as b 0).1 (bar as b 0).2 (bar as b 1).2 rfl
    have h₁ : σ (bar as b 1) + 1 ≤ σ (bar as b 2) :=
      hchain (bar as b 1).1 (bar as b 1).2 (bar as b 2).2 rfl
    have h₂ : σ (bar as b 2) + b ≤ 2 * b + 1 := hend (bar as b 2).1 (bar as b 2).2 rfl
    omega
  let t (j : ℕ) := if hj : j < as.length then σ (item b hj) else 0
  refine FlowShop.sublist_of_two_windows (r := b + 1) hsum t ?_ ?_ ?_
  · intro j hj
    have hm := hsep (item b hj) (bar as b 1) (Nat.succ_ne_zero _) (item_data b hj).1
    rw [(item_data b hj).2, hmid] at hm
    simp only [t, dite_eq_left hj]
    exact hm
  · intro j hj
    have he := hend (row b hj) (item b hj).2 (by change 0 + 1 = _; rw [row_eq]; rfl)
    change σ (item b hj) + taskLength _ (item b hj) ≤ 2 * b + 1 at he
    rw [(item_data b hj).2] at he
    simp only [t, dite_eq_left hj]
    omega
  · intro j hj k hk hjk
    have hm := hsep (item b hj) (item b hk) (Nat.succ_lt_succ hjk).ne
      ((item_data b hj).1.trans (item_data b hk).1.symm)
    rwa [(item_data b hj).2, (item_data b hk).2, ← show t j = _ from dite_eq_left hj,
      ← show t k = _ from dite_eq_left hk] at hm

private theorem schedule (hsum : as.sum = 2 * b) (hpos : ∀ a ∈ as, 0 < a)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    JobShopSchedulingFeasible (twoWindowShop as b) := by
  obtain ⟨s, hs, hb⟩ := h
  obtain ⟨t, _, hwin, hpair⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := b + 1)
    (d := 2 * b + 1) (by omega) (by omega) (by omega)
  let σ (x : Task (twoWindowShop as b)) := if x.1.val = 0 then [0, b, b + 1].getD x.2.val 0
    else t.getD (x.1.val - 1) 0
  have hitem (j : ℕ) (hj : j < as.length) : σ (item b hj) = t.getD j 0 := rfl
  have hp (j : ℕ) (hj : j < as.length) : 0 < as.getD j 0 := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hpos _ (List.getElem_mem hj)
  let before (x y : Task (twoWindowShop as b)) := σ x < σ y ∧ σ x + taskLength _ x ≤ σ y
  have hbar (j : ℕ) (hj : j < as.length) :
      before (bar as b 1) (item b hj) ∨ before (item b hj) (bar as b 1) := by
    simp only [before, hitem, (item_data b hj).2]
    change (b < t.getD j 0 ∧ b + 1 ≤ t.getD j 0) ∨
      (t.getD j 0 < b ∧ t.getD j 0 + as.getD j 0 ≤ b)
    have := hp j hj
    rcases hwin j hj with hw | hw <;> omega
  have hsep (x y : Task (twoWindowShop as b)) (he : taskProcessor _ x = taskProcessor _ y) :
      x = y ∨ before x y ∨ before y x := by
    have h₀ : taskProcessor _ (bar as b 0) = 2 := rfl
    have h₁ : taskProcessor _ (bar as b 1) = 1 := rfl
    have h₂ : taskProcessor _ (bar as b 2) = 3 := rfl
    have hi (j : ℕ) (hj : j < as.length) := (item_data b hj).1
    rcases task_cases x with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;>
      rcases task_cases y with rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;>
      simp [h₀, h₁, h₂, hi] at he
    all_goals try exact .inl rfl
    · exact .inr (hbar k hk)
    · exact .inr (hbar j hj).symm
    · by_cases hjk : j = k
      · subst k
        exact .inl rfl
      right
      have hdisj : t.getD j 0 + as.getD j 0 ≤ t.getD k 0 ∨
          t.getD k 0 + as.getD k 0 ≤ t.getD j 0 := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact hpair j hj k hk hlt
        · exact (hpair k hk j hj hgt).symm
      simp only [before, hitem, (item_data b hj).2, (item_data b hk).2]
      have := hp j hj
      have := hp k hk
      omega
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro x y he hxy
    rcases hsep x y he with h | h | h
    · exact h
    · exact (h.1.ne hxy).elim
    · exact (h.1.ne hxy.symm).elim
  · intro x y he hxy
    rcases hsep x y he with rfl | h | h
    · exact (lt_irrefl _ hxy).elim
    · exact (h.1.not_ge hxy.le).elim
    · exact h.2
  · rintro ⟨_ | j, hj⟩ k k' he
    · change Fin 3 at k k'
      fin_cases k <;> fin_cases k' <;> simp at he
      · exact (Nat.zero_add b).le
      · exact le_rfl
    · have hj' : j < as.length := by simpa [twoWindowShop] using hj
      have hlen : ((twoWindowShop as b).2.1.get (row b hj')).length = 1 := by rw [row_eq]; rfl
      have := k'.isLt.trans_eq hlen
      omega
  · intro j k _
    suffices ∀ x : Task (twoWindowShop as b), σ x + taskLength _ x ≤ 2 * b + 1 from this ⟨j, k⟩
    intro x
    rcases task_cases x with rfl | rfl | rfl | ⟨m, hm, rfl⟩
    · change 0 + b ≤ 2 * b + 1
      omega
    · change b + 1 ≤ 2 * b + 1
      omega
    · change b + 1 + b ≤ 2 * b + 1
      omega
    · rw [hitem, (item_data b hm).2]
      rcases hwin m hm with hw | hw <;> omega

end Schedule

/-- For any list of natural weights, double the entries, discard zeros, and take the
original total for the window length. The resulting shop is feasible exactly when some
sublist of the original list has sum equal to half the total (twice its sum is the total). -/
public theorem twoWindowShop_feasible_iff (as : List ℕ) :
    JobShopSchedulingFeasible (twoWindowShop ((as.map (· * 2)).filter (· != 0)) as.sum) ↔
      Partition.PartitionFeasible as := by
  have hsum : ((as.map (· * 2)).filter (· != 0)).sum = 2 * as.sum := by
    rw [List.sum_filter_bne_zero]
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  rw [Partition.feasible_iff_doubled_sublist]
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := extract hsum h
    exact ⟨s, hs.trans List.filter_sublist, he⟩
  · rintro ⟨s, hs, he⟩
    apply schedule hsum
    · intro a ha
      exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp ha).2)
    · exact ⟨s.filter (· != 0), hs.filter _, (List.sum_filter_bne_zero s).trans he⟩

/-! ## Encoding the jobs -/

open Computability ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyDecode polyEncode)

-- Three frames surround a weight: the length in the pair, the task in its job,
-- and the job in the list of jobs. The unframed field in the pair is processor 1.
private def itemFrame (p : Bits) : Bits := delimit (delimit (delimit p ++ encodeNat 1))

private def chunk (c : Bool) : Bits := List.replicate 7 true ++ [c]

private theorem itemFrame_eq (p : Bits) :
    p.flatMap chunk ++ itemFrame [] = itemFrame p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [List.flatMap_cons, List.append_assoc, ih]
    rfl

-- The canonical encoding of zero is the only empty payload. Emit nothing for it.
private def closeItem (last : Option Bool) : Bits := if last.isSome then itemFrame [] else []

private theorem items_encode (as : List ℕ) :
    blocks [] chunk closeItem (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode ((as.filter (· != 0)).map fun a => [(a, 1)] : List (List (ℕ × ℕ))) := by
  induction as with
  | nil => rw [List.flatMap_nil, blocks_nil]; rfl
  | cons a as ih =>
    rw [List.flatMap_cons, blocks_frame, ih, List.nil_append]
    by_cases ha : a = 0
    · subst a
      rfl
    have hne : encodeNat a ≠ [] := mt Emit3.encodeNat_eq_nil.mp ha
    have hc : closeItem (encodeNat a).getLast? = itemFrame [] := by
      simp [closeItem, hne]
    rw [hc, itemFrame_eq, List.filter_cons_of_pos (by simpa using ha), List.map_cons]
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    have hempty : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    rw [hempty, List.append_nil, itemFrame, ← BinaryNatEncoding.bitEncode_nat a,
      ← BinaryNatEncoding.bitEncode_nat 1]
    rfl

private def separator (p : Bits) : Bits :=
  delimit (delimit p ++ encodeNat 2) ++
    (delimit (bitEncode ((1, 1) : ℕ × ℕ)) ++ (delimit (delimit p ++ encodeNat 3) ++ []))

private def assemble (x : Bits) : Bits :=
  delimit (encodeNat 3) ++
    (delimit (delimit (separator (firstFrame x)) ++ blocks [] chunk closeItem (afterFrame x)) ++
      ([true] ++ firstFrame x))

private theorem assemble_encode (as : List ℕ) (b : ℕ) :
    assemble (encodeSS as b) = bitEncode (twoWindowShop (as.filter (· != 0)) b) := by
  rw [assemble, encodeSS, firstFrame_delimit, afterFrame_delimit, items_encode,
    List.singleton_append, ← Emit3.encodeNat_bit1]
  unfold separator
  simp only [← BinaryNatEncoding.bitEncode_nat]
  rfl

private theorem polyAssemble : IsPolyTime assemble := by
  have hsep : IsPolyTime (fun x => separator (firstFrame x)) :=
    polyPack (polyPack polyFirstFrame (polyConst (encodeNat 2)))
      (polyPack (polyConst (bitEncode ((1, 1) : ℕ × ℕ)))
        (polyPack (polyPack polyFirstFrame (polyConst (encodeNat 3))) (polyConst [])))
  exact polyPack (polyConst (encodeNat 3))
    (polyPack (polyPack hsep (polyAfterFrame.comp (polyBlocks [] chunk closeItem)))
      (polyAppend (polyConst [true]) polyFirstFrame))

private def reducePartition (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then assemble (Partition.reduceToSubsetSum x) else []

private theorem polyReduce : IsPolyTime reducePartition :=
  polyIte (polyDecodable_list polyDecodable_nat id (polyDecode polyEncode))
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyAssemble) (polyConst [])

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = jobShopSchedulingDec (reducePartition x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, reducePartition, hd, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  | some as =>
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, reducePartition, Partition.reduceToSubsetSum, hd,
      Option.isSome_some, ↓reduceIte, assemble_encode, jobShopSchedulingDec, bitDecode_bitEncode,
      decide_eq_true_eq, twoWindowShop_wellFormed, true_and, twoWindowShop_feasible_iff]

/-- **SAT reduces to JOB-SHOP SCHEDULING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18]; Garey, Johnson, and Sethi
(1976). -/
public theorem satDec_polyManyOneRed_jobShopScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec jobShopSchedulingDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reducePartition, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
