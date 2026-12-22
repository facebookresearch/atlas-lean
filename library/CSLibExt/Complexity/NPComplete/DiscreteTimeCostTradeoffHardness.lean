/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to DISCRETE TIME-COST TRADEOFF

Reduce via binary PARTITION. The PARTITION membership machine supplies the doubled weights
and the original sum. Put the activities in series, assigning each doubled weight entirely
to time or entirely to cost. The two bounds force both totals to equal the original sum.
This gives ordinary NP-hardness; it does not establish strong NP-hardness.

The machine normalizes even noncanonical decodable number payloads. On its output, two
passes write the alternatives and arcs. The arc pass skips the final singleton suffix;
the suffix length gives the arc endpoints, so arcs are listed in reverse order. A separate
framing check sends undecodable inputs to the empty string, not the empty project.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

open BitstringEncoding BinaryNatEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open MetaMathlibExt.Complexity.NPComplete.Partition

/-! ### The chain and its realizations -/

-- A zero weight needs just one alternative, since times must increase strictly.
private def menu (a : ℕ) : List (ℕ × ℕ) :=
  if a = 0 then [(0, 0)] else [(0, a), (a, 0)]

private def chainArcs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).reverse.map fun j => (j, j + 1)

private def project (ds : List ℕ) (s : ℕ) : DiscreteTimeCostTradeoffInstance :=
  (ds.length, chainArcs ds.length, ds.map menu, s, s)

private theorem mem_chainArcs {n : ℕ} {a : ℕ × ℕ} :
    a ∈ chainArcs n ↔ ∃ j, j + 1 < n ∧ (j, j + 1) = a := by
  simp only [chainArcs, List.mem_map, List.mem_reverse, List.mem_range, Nat.lt_sub_iff_add_lt]

private theorem project_wellFormed (ds : List ℕ) (s : ℕ) : WellFormed (project ds s) := by
  refine ⟨?_, List.length_map menu, ?_⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_chainArcs.mp ha
    exact ⟨Nat.lt_succ_self _, hj⟩
  · intro l hl
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    by_cases ha : a = 0
    · simp [menu, ha]
    · simp [menu, ha, Nat.pos_of_ne_zero ha]

private theorem chainFinish (ds : List ℕ) (s : ℕ) (σ : ℕ → ℕ) :
    EarlyFinishAtMost (project ds s) σ s ↔
      ∑ j ∈ Finset.range ds.length, time (project ds s) σ j ≤ s := by
  let t := time (project ds s) σ
  constructor
  · rintro ⟨S, hprec, hdue⟩
    have pre (k : ℕ) (hk : k < ds.length) : ∑ j ∈ Finset.range k, t j ≤ S k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact (Nat.add_le_add_right (ih (by omega)) _).trans
          (hprec (k, k + 1) (mem_chainArcs.mpr ⟨k, hk, rfl⟩))
    cases h : ds.length with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ]
      exact (Nat.add_le_add_right (pre k (by omega)) _).trans (hdue k (show k < ds.length by omega))
  · intro h
    refine ⟨fun v => ∑ j ∈ Finset.range v, t j, ?_, ?_⟩
    · intro a ha
      obtain ⟨j, _, rfl⟩ := mem_chainArcs.mp ha
      exact (Finset.sum_range_succ t j).symm.le
    · intro v hv
      change (∑ j ∈ Finset.range v, t j) + t v ≤ s
      rw [← Finset.sum_range_succ]
      exact (Finset.sum_le_sum_of_subset (Finset.range_mono hv)).trans h

-- Record the two sums before imposing either bound.
private def totals (ds : List ℕ) (s t c : ℕ) : Prop :=
  ∃ σ : ℕ → ℕ, (∀ v < ds.length, σ v < (alternatives (project ds s) v).length) ∧
    (∑ v ∈ Finset.range ds.length, time (project ds s) σ v) = t ∧
    (∑ v ∈ Finset.range ds.length, cost (project ds s) σ v) = c

private theorem totals_cons (a : ℕ) (ds : List ℕ) (s t c : ℕ) :
    totals (a :: ds) s t c ↔ ∃ p ∈ menu a, ∃ u v,
      totals ds s u v ∧ u + p.1 = t ∧ v + p.2 = c := by
  have split (σ : ℕ → ℕ) :
      (∀ i < (a :: ds).length, σ i < (alternatives (project (a :: ds) s) i).length) ↔
        σ 0 < (menu a).length ∧
        ∀ i < ds.length, σ (i + 1) < (alternatives (project ds s) i).length := by
    simp only [List.length_cons, Nat.forall_lt_succ_left, alternatives, project, List.map_cons,
      List.getD_cons_zero, List.getD_cons_succ]
  unfold totals
  simp only [split]
  simp only [List.length_cons, Finset.sum_range_succ', time, cost, alternatives, project,
    List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
  constructor
  · rintro ⟨σ, ⟨h0, hs⟩, ht, hc⟩
    refine ⟨(menu a).getD (σ 0) (0, 0), ?_, _, _, ⟨fun i => σ (i + 1), hs, rfl, rfl⟩, ht, hc⟩
    simp [List.getD, List.getElem?_eq_getElem h0]
  · rintro ⟨p, hp, u, v, ⟨σ, hs, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine ⟨fun j => Nat.casesOn (motive := fun _ => ℕ) j i σ, ⟨hi, hs⟩, ?_, ?_⟩ <;>
      simp [List.getD, List.getElem?_eq_getElem hi]

private theorem totals_iff (ds : List ℕ) (s t c : ℕ) :
    totals ds s t c ↔ (∃ r : List ℕ, r.Sublist ds ∧ r.sum = t) ∧ t + c = ds.sum := by
  induction ds generalizing t c with
  | nil => simp [totals, eq_comm]
  | cons a ds ih =>
    have hm (p : ℕ × ℕ) : p ∈ menu a ↔ p = (0, a) ∨ p = (a, 0) := by
      by_cases ha : a = 0 <;> simp [menu, ha]
    simp only [totals_cons, ih, hm, List.sum_cons]
    constructor
    · rintro ⟨p, hp, u, v, ⟨⟨r, hr, rfl⟩, he⟩, rfl, rfl⟩
      rcases hp with rfl | rfl
      · exact ⟨⟨r, hr.cons a, rfl⟩, by dsimp; omega⟩
      · exact ⟨⟨a :: r, hr.cons_cons a, by simp [add_comm]⟩, by dsimp; omega⟩
    · rintro ⟨⟨r, hr, rfl⟩, he⟩
      rcases List.sublist_cons_iff.mp hr with hr | ⟨l, rfl, hl⟩
      · have := hr.sum_le_sum (fun _ _ => Nat.zero_le _)
        exact ⟨(0, a), .inl rfl, r.sum, c - a, ⟨⟨r, hr, rfl⟩, by omega⟩, rfl, by dsimp; omega⟩
      · rw [List.sum_cons] at he ⊢
        exact ⟨(a, 0), .inr rfl, l.sum, c, ⟨⟨l, hl, rfl⟩, by omega⟩, Nat.add_comm _ _, rfl⟩

private theorem project_correct (as : List ℕ) :
    PartitionFeasible as ↔ DiscreteTimeCostTradeoffFeasible (project (as.map (· * 2)) as.sum) := by
  let ds := as.map (· * 2)
  have hd : ds.sum = as.sum * 2 := by simpa [ds] using List.sum_map_mul_right as id 2
  rw [feasible_iff_doubled_sublist]
  constructor
  · intro h
    obtain ⟨σ, hv, ht, hc⟩ := (totals_iff ds as.sum as.sum as.sum).mpr ⟨h, by omega⟩
    exact ⟨σ, hv, (chainFinish ds as.sum σ).mpr ht.le, hc.le⟩
  · rintro ⟨σ, hv, he, hc⟩
    have ht := (chainFinish ds as.sum σ).mp he
    change ∑ v ∈ Finset.range ds.length, cost (project ds as.sum) σ v ≤ as.sum at hc
    obtain ⟨⟨r, hr, heq⟩, hadd⟩ := (totals_iff ds as.sum _ _).mp ⟨σ, hv, rfl, rfl⟩
    exact ⟨r, hr, by omega⟩

/-! ### Writing rows from a list of binary weights -/

-- Reserving quadratic space for the unprocessed suffix lets each step spend linearly
-- many bits on a row (including binary indices) without increasing the state length.
private def rowState (x out : Bits) : Bits :=
  delimit x ++ (delimit (List.replicate (16 * x.length ^ 2) false) ++ out)

private theorem polyRows (row : Bits → Bits) (result : List ℕ → Bits)
    (hp : IsPolyTime row) (hn : result [] = [])
    (hr : ∀ a ds, result (a :: ds) = row (bitEncode (a :: ds)) ++ result ds)
    (hb : ∀ (a : ℕ) ds, (row (bitEncode (a :: ds))).length ≤ 16 * (bitEncode (a :: ds)).length) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ds, f (bitEncode ds) = result ds := by
  let output (s : Bits) := afterFrame (afterFrame s)
  let next (s : Bits) := rowState (afterFrame (firstFrame s)) (output s ++ row (firstFrame s))
  -- Guard arbitrary strings too: the iteration theorem requires a global bound.
  let step (s : Bits) := if (firstFrame s).isEmpty then s else
    if decide ((next s).length ≤ s.length) then next s else s
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hstate {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun x => rowState (f x) (g x)) := by
    have hpad : IsPolyTime (fun x : Bits => List.replicate (16 * x.length ^ 2) false) := by
      convert polySize (Polynomial.C 16 * Polynomial.X ^ 2) using 2 with x
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact polyPack hf (polyPack (hf.comp hpad) hg)
  have hout : IsPolyTime output := polyAfterFrame.comp polyAfterFrame
  have hnext : IsPolyTime next := hstate (polyFirstFrame.comp polyAfterFrame)
    (polyAppend hout (polyFirstFrame.comp hp))
  have hstep : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyIte ((polyPair hid hnext).comp polyLengthLe) hnext hid)
  have hit := hstep.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [step, decide_eq_true_eq]
    split_ifs <;> omega
  refine ⟨_, ((hstate hid (polyConst [])).comp hit).comp hout, fun ds => ?_⟩
  have run (xs : List ℕ) (out : Bits) (k : ℕ) (hk : (bitEncode xs).length ≤ k) :
      output (step^[k] (rowState (bitEncode xs) out)) = out ++ result xs := by
    induction xs generalizing out k with
    | nil =>
      have fix : step (rowState [] out) = rowState [] out := by simp [step, rowState]
      change output (step^[k] (rowState [] out)) = _
      rw [Function.iterate_fixed fix, hn]
      simp [output, rowState]
    | cons a xs ih =>
      have lt : (bitEncode xs).length < (bitEncode (a :: xs)).length := by
        rw [bitEncode_cons, List.length_append, length_delimit]; omega
      have hd : afterFrame (bitEncode (a :: xs)) = bitEncode xs := by
        rw [bitEncode_cons, afterFrame_delimit]
      have hlen : (next (rowState (bitEncode (a :: xs)) out)).length ≤
          (rowState (bitEncode (a :: xs)) out).length := by
        simp only [next, output, rowState, firstFrame_delimit, afterFrame_delimit, hd,
          List.length_append, length_delimit, List.length_replicate]
        have sq := Nat.pow_le_pow_left lt 2
        nlinarith [hb a xs]
      have hne : (bitEncode (a :: xs)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_length_pos (by omega)
      have one : step (rowState (bitEncode (a :: xs)) out) =
          rowState (bitEncode xs) (out ++ row (bitEncode (a :: xs))) := by
        simp only [step, decide_eq_true hlen, ↓reduceIte]
        simp [next, output, rowState, hne, hd]
      obtain _ | k := k
      · omega
      rw [Function.iterate_succ_apply, one, ih _ k (by omega), hr, List.append_assoc]
  exact run ds [] _ (by
    rw [length_bitEncode_bits]
    simp only [rowState, List.length_append, length_delimit]
    omega)

-- Count the remaining frames by summing a list with one unit per frame. This reuses
-- the binary arithmetic of the PARTITION membership machine for the arc endpoints.
private def countPayload (x : Bits) : Bits :=
  firstFrame (reduceToSubsetSum (marks (delimit (encodeNat 1)) x))

private theorem polyCountPayload : IsPolyTime countPayload :=
  ((polyBlocks _ _ _).comp MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private theorem countPayload_encode (ds : List ℕ) :
    countPayload (bitEncode ds) = bitEncode ds.length := by
  have h : marks (delimit (encodeNat 1)) (bitEncode ds) =
      bitEncode (List.replicate ds.length (1 : ℕ)) := by
    change marks _ ((ds.map bitEncode).map delimit).flatten = _
    rw [marks_frames, List.length_map]
    induction ds with
    | nil => rfl
    | cons a ds ih =>
      rw [List.length_cons, List.replicate_succ, List.replicate_succ, List.flatten_cons,
        bitEncode_cons, ih]
      rfl
  rw [countPayload, h, reduceToSubsetSum, bitDecode_bitEncode]
  simp [encodeSS]

private theorem polyArcs :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ds : List ℕ,
      f (bitEncode ds) = bitEncode (chainArcs ds.length) := by
  let row (x : Bits) := if (afterFrame x).isEmpty then [] else
    delimit (delimit (countPayload (afterFrame (afterFrame x))) ++ countPayload (afterFrame x))
  have hp : IsPolyTime row := polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst [])
    ((polyPack ((polyAfterFrame.comp polyAfterFrame).comp polyCountPayload)
      (polyAfterFrame.comp polyCountPayload)).comp polyDelimit)
  have he (a b : ℕ) (ds : List ℕ) : row (bitEncode (a :: b :: ds)) =
      delimit (bitEncode (ds.length, ds.length + 1)) := by
    have hne : (bitEncode (b :: ds)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_length_pos (by
        rw [bitEncode_cons, List.length_append, length_delimit]
        omega)
    unfold row
    rw [bitEncode_cons, afterFrame_delimit, hne, ite_eq_right (by decide), countPayload_encode,
      bitEncode_cons, afterFrame_delimit, countPayload_encode]
    rfl
  refine polyRows row (fun ds => bitEncode (chainArcs ds.length)) hp rfl ?_ ?_
  · intro a ds
    cases ds with
    | nil => unfold row; rw [bitEncode_cons, afterFrame_delimit]; rfl
    | cons b ds =>
      rw [he]
      simp only [chainArcs, List.length_cons, Nat.add_sub_cancel, List.range_succ,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        bitEncode_cons]
  · intro a ds
    cases ds with
    | nil => unfold row; rw [bitEncode_cons, afterFrame_delimit]; exact Nat.zero_le _
    | cons b ds =>
      rw [he, length_delimit, bitEncode_pair_nat_length]
      have hl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
        (bitDecode_bitEncode (a :: b :: ds))
      have h₁ : ds.length.size ≤ ds.length := Nat.size_le.mpr Nat.lt_two_pow_self
      have h₂ : (ds.length + 1).size ≤ ds.length + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [List.length_cons] at hl
      dsimp only
      omega

private theorem polyMenus :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ds : List ℕ,
      f (bitEncode ds) = bitEncode (ds.map menu) := by
  let row (x : Bits) := if (firstFrame x).isEmpty then delimit (bitEncode (menu 0)) else
    delimit (delimit (delimit [] ++ firstFrame x) ++ (delimit (delimit (firstFrame x)) ++ []))
  have hp : IsPolyTime row := polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    ((polyPack (polyPack (polyConst []) polyFirstFrame)
      (polyPack (polyFirstFrame.comp polyDelimit) (polyConst []))).comp polyDelimit)
  have he (a : ℕ) (ds : List ℕ) : row (bitEncode (a :: ds)) = delimit (bitEncode (menu a)) := by
    unfold row
    simp only [bitEncode_cons, firstFrame_delimit, List.isEmpty_iff, bitEncode_nat,
      Emit3.encodeNat_eq_nil]
    by_cases ha : a = 0
    · simp [ha]
    · rw [ite_eq_right ha, menu, ite_eq_right ha, bitEncode_cons, bitEncode_cons]
      change _ = delimit (delimit (delimit [] ++ encodeNat a) ++
        (delimit (delimit (encodeNat a) ++ []) ++ []))
      rw [List.append_nil (delimit (encodeNat a))]
  refine polyRows row (fun ds => bitEncode (ds.map menu)) hp rfl ?_ ?_
  · intro a ds
    rw [he, List.map_cons, bitEncode_cons]
  · intro a ds
    have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    rw [he, length_delimit, bitEncode_cons a, List.length_append, length_delimit,
      length_bitEncode]
    unfold menu
    split <;> simp only [bitEncode_cons, List.length_append, length_delimit,
      bitEncode_pair_nat_length, hnil, List.length_nil, Nat.size_zero] <;> omega

/-! ### The total reduction on bit strings -/

private def fromPartition (x : Bits) : Bits :=
  match bitDecode (α := List ℕ) x with
  | none => []
  | some as => bitEncode (project (as.map (· * 2)) as.sum)

private theorem polyFromPartition : IsPolyTime fromPartition := by
  obtain ⟨arcs, ha, ea⟩ := polyArcs
  obtain ⟨menus, hm, em⟩ := polyMenus
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have valid := polyDecodable_list polyDecodable_nat _ hid
  have fields := polyPack (polyAfterFrame.comp polyCountPayload)
    (polyPack (polyAfterFrame.comp ha) (polyPack (polyAfterFrame.comp hm)
      (polyPack polyFirstFrame polyFirstFrame)))
  convert polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp fields)
    (polyConst []) using 2 with x
  cases h : bitDecode (α := List ℕ) x with
  | none => simp [fromPartition, h]
  | some as =>
    have enc : encodeSS (as.map (· * 2)) as.sum =
        delimit (bitEncode as.sum) ++ bitEncode (as.map (· * 2)) := by
      rw [bitEncode_eq_flatMap]; rfl
    simp only [fromPartition, h, Option.isSome_some, ↓reduceIte, Function.comp_apply,
      reduceToSubsetSum, enc, afterFrame_delimit, firstFrame_delimit, countPayload_encode, ea, em]
    rfl

private theorem fromPartition_correct (x : Bits) :
    partitionDec x = discreteTimeCostTradeoffDec (fromPartition x) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none => rw [partitionDec, fromPartition, h]; rfl
  | some as =>
    simp only [partitionDec, fromPartition, h, discreteTimeCostTradeoffDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      and_iff_right (project_wellFormed _ _)]
    exact project_correct as

/-- **SAT reduces to DISCRETE TIME-COST TRADEOFF.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: De, Dunne, Ghosh, and Wells (1997). -/
public theorem satDec_polyManyOneRed_discreteTimeCostTradeoff :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec discreteTimeCostTradeoffDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fromPartition, polyFromPartition, fromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff
