/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DVectorCoveringDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to D-VECTOR COVERING

The reduction goes through binary PARTITION. For positive total weight `t`, it turns each entry
`a` into the one-dimensional vector `[2a / t]` and asks for two unit covers. The total load is
two, so the two covers must each have load one. A zero total maps to two unit vectors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DVectorCovering

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (encodeSS noSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private def covering (weights : List ℕ) (target : ℕ) : DVectorCoveringInstance :=
  (1, weights.map fun a => [(a, target)], 2)

private theorem covering_iff (weights : List ℕ) (target : ℕ) (ht : 0 < target)
    (hsum : weights.sum = 2 * target) :
    (∃ s : List ℕ, s.Sublist weights ∧ s.sum = target) ↔
      WellFormed (covering weights target) ∧ DVectorCoveringFeasible (covering weights target) := by
  classical
  let i := covering weights target
  let weight (j : Fin i.2.1.length) : ℕ := weights[j.val]'(by
    simpa [i, covering] using j.isLt)
  have hlist : (List.finRange i.2.1.length).map weight = weights := by
    apply List.ext_getElem
    · calc
        ((List.finRange i.2.1.length).map weight).length =
            (List.finRange i.2.1.length).length := List.length_map weight
        _ = i.2.1.length := List.length_finRange
        _ = weights.length := List.length_map _
    · intro n hn hm
      simp [weight]
  have htotal : ∑ j, weight j = 2 * target := by
    rw [← Fin.sum_ofFn, List.ofFn_eq_map, hlist, hsum]
  have hsub := List.exists_sublist_map_sum_eq_iff (List.finRange i.2.1.length)
    (List.nodup_finRange _) weight target
  rw [hlist] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  have hcover (S : Finset (Fin i.2.1.length)) :
      IsUnitCover i S ↔ target ≤ ∑ j ∈ S, weight j := by
    have hcomponent (j : Fin i.2.1.length) : component i j 0 = (weight j : ℚ) / target := by
      have hrow : i.2.1.get j = [(weight j, target)] := by
        exact List.getElem_map (fun a : ℕ => [(a, target)]) (l := weights) (i := j.val)
          (h := j.isLt)
      calc
        component i j 0 = toRat (([(weight j, target)] : List (ℕ × ℕ)).getD 0 (0, 1)) :=
          congrArg (fun row : List (ℕ × ℕ) => toRat (row.getD 0 (0, 1))) hrow
        _ = _ := rfl
    have hload : (1 : ℚ) ≤ ∑ j ∈ S, component i j 0 ↔ target ≤ ∑ j ∈ S, weight j := by
      simp only [hcomponent, ← sum_div, le_div_iff₀ (Nat.cast_pos.mpr ht : (0 : ℚ) < target),
        one_mul, ← Nat.cast_sum, Nat.cast_le]
    refine ⟨fun h => hload.mp (h 0 Nat.one_pos), fun h t ht' => ?_⟩
    have : t = 0 := by change t < 1 at ht'; omega
    subst t
    exact hload.mpr h
  rw [hsub]
  constructor
  · rintro ⟨S, hS⟩
    have hcompl : ∑ j ∈ Sᶜ, weight j = target := by
      have h := S.sum_add_sum_compl weight
      omega
    have hentry (j : Fin i.2.1.length) : weight j ≤ target := by
      by_cases hj : j ∈ S
      · exact (single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) hj).trans_eq hS
      · exact (single_le_sum (f := weight) (fun _ _ => Nat.zero_le _)
          (mem_compl.mpr hj)).trans_eq hcompl
    refine ⟨⟨Nat.one_pos, ?_, Nat.zero_lt_succ 1⟩, ?_⟩
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp ha
      let j : Fin i.2.1.length := ⟨k.val, by simp [i, covering]⟩
      have hj : weight j = a := hk
      have hle : a ≤ target := hj ▸ hentry j
      simp [covering, ht, hle]
    · let assign : Fin i.2.1.length → Fin 2 := fun j => if j ∈ S then 0 else 1
      have h₀ : univ.filter (fun j => assign j = 0) = S := by
        ext j
        by_cases hj : j ∈ S <;> simp [assign, hj]
      have h₁ : univ.filter (fun j => assign j = 1) = Sᶜ := by
        ext j
        by_cases hj : j ∈ S <;> simp [assign, hj]
      refine ⟨2, assign, ?_⟩
      change 2 ≤ (univ.filter fun b =>
        IsUnitCover i (univ.filter fun j => assign j = b)).card
      rw [filter_true_of_mem]
      · simp
      · intro b _
        fin_cases b
        · apply (hcover _).mpr
          change target ≤ ∑ j ∈ univ.filter (fun j => assign j = 0), weight j
          rw [h₀, hS]
        · apply (hcover _).mpr
          change target ≤ ∑ j ∈ univ.filter (fun j => assign j = 1), weight j
          rw [h₁, hcompl]
  · rintro ⟨_, m, f, hf⟩
    let fiber (b : Fin m) := univ.filter fun j => f j = b
    obtain ⟨b, hb, c, hc, hne⟩ := one_lt_card.mp (show 1 < _ from hf)
    have h₀ : target ≤ ∑ j ∈ fiber b, weight j := (hcover (fiber b)).mp (mem_filter.mp hb).2
    have h₁ : target ≤ ∑ j ∈ fiber c, weight j := (hcover (fiber c)).mp (mem_filter.mp hc).2
    have hsubset : fiber c ⊆ (fiber b)ᶜ := by
      intro j hj
      have hfc := (mem_filter.mp hj).2
      exact mem_compl.mpr (fun hj' => hne ((mem_filter.mp hj').2.symm.trans hfc))
    have hle : (∑ j ∈ fiber c, weight j) ≤ ∑ j ∈ (fiber b)ᶜ, weight j :=
      sum_le_sum_of_subset hsubset
    have h : (∑ j ∈ fiber b, weight j) + (∑ j ∈ (fiber b)ᶜ, weight j) = 2 * target := by
      rw [sum_add_sum_compl, htotal]
    refine ⟨fiber b, le_antisymm ?_ h₀⟩
    exact Nat.le_of_add_le_add_right (calc
      (∑ j ∈ fiber b, weight j) + target ≤
          (∑ j ∈ fiber b, weight j) + (∑ j ∈ (fiber b)ᶜ, weight j) :=
        Nat.add_le_add_left (h₁.trans hle) _
      _ = 2 * target := h
      _ = target + target := Nat.two_mul _)

/-! ### Writing the vectors in polynomial time -/

private abbrev Bits := List Bool

private def vectorFrame (numerator denominator : Bits) : Bits :=
  delimit (delimit (delimit numerator ++ denominator))

-- As the unread suffix shrinks, this padding frees enough space for each new output frame.
private def writerState (denominator pending out : Bits) : Bits :=
  delimit denominator ++ (delimit pending ++
    (delimit (List.replicate (4 * (denominator.length + pending.length) ^ 2) false) ++ out))

private def advanceWriter (s : Bits) : Bits :=
  let d := firstFrame s
  let pending := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame (afterFrame s))
  writerState d (afterFrame pending) (out ++ vectorFrame (firstFrame pending) d)

private def writerStep (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((advanceWriter s).length ≤ s.length) then advanceWriter s else s

private theorem polyVectorFrame {n d : Bits → Bits} (hn : IsPolyTime n) (hd : IsPolyTime d) :
    IsPolyTime fun x => vectorFrame (n x) (d x) :=
  ((polyPack hn hd).comp polyDelimit).comp polyDelimit

private theorem polyWriterState {d p o : Bits → Bits} (hd : IsPolyTime d)
    (hp : IsPolyTime p) (ho : IsPolyTime o) :
    IsPolyTime fun x => writerState (d x) (p x) (o x) := by
  have hpad := (polyAppend hd hp).comp (polySize (Polynomial.C 4 * Polynomial.X ^ 2))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, List.length_append] at hpad
  exact polyPack hd (polyPack hp (polyPack hpad ho))

private theorem polyWriterStep : IsPolyTime writerStep := by
  have hi : IsPolyTime (fun x : Bits => x) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have hp := polyAfterFrame.comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have ha : IsPolyTime advanceWriter := polyWriterState polyFirstFrame (hp.comp polyAfterFrame)
    (polyAppend ho (polyVectorFrame (hp.comp polyFirstFrame) polyFirstFrame))
  exact polyIte (hp.comp polyIsEmpty) hi
    (polyIte ((polyPair hi ha).comp polyLengthLe) ha hi)

private theorem writerStep_cons (d n rest out : Bits) :
    writerStep (writerState d (delimit n ++ rest) out) =
      writerState d rest (out ++ vectorFrame n d) := by
  have hne : (delimit n ++ rest).isEmpty = false := by cases n <;> rfl
  have hsize : (writerState d rest (out ++ vectorFrame n d)).length ≤
      (writerState d (delimit n ++ rest) out).length := by
    let a := d.length + rest.length
    let b := d.length + (delimit n ++ rest).length
    have hab : a + 1 ≤ b := by simp [a, b, length_delimit]
    have hsq : a ^ 2 + b ≤ b ^ 2 := by
      rw [pow_two, pow_two]
      calc
        a * a + b ≤ a * b + b := Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (by omega)) _
        _ = (a + 1) * b := (Nat.succ_mul a b).symm
        _ ≤ b * b := Nat.mul_le_mul_right _ hab
    simp only [writerState, vectorFrame, List.length_append, length_delimit,
      List.length_replicate] at *
    dsimp only [a, b] at hsq
    simp only [List.length_append, length_delimit] at hsq
    omega
  have ha : advanceWriter (writerState d (delimit n ++ rest) out) =
      writerState d rest (out ++ vectorFrame n d) := by simp [advanceWriter, writerState]
  have hp : (firstFrame (afterFrame (writerState d (delimit n ++ rest) out))).isEmpty =
      false := by simp [writerState, hne]
  simp only [writerStep, hp, Bool.false_eq_true, ↓reduceIte, ha, decide_eq_true_eq,
    ite_eq_left hsize]

private def writeVectors (d pending : Bits) : Bits :=
  let s := writerState d pending []
  afterFrame (afterFrame (afterFrame (writerStep^[(bitEncode s).length + 1] s)))

private theorem polyWriteVectors {d p : Bits → Bits} (hd : IsPolyTime d) (hp : IsPolyTime p) :
    IsPolyTime fun x => writeVectors (d x) (p x) := by
  have hi := polyWriterStep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [writerStep, decide_eq_true_eq]
    split_ifs <;> omega)
  exact ((polyWriterState hd hp (polyConst [])).comp hi).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem writer_iterate (d : Bits) (ns : List Bits) (out : Bits) (k : ℕ)
    (hk : ns.length ≤ k) :
    writerStep^[k] (writerState d (ns.flatMap delimit) out) =
      writerState d [] (out ++ ns.flatMap fun n => vectorFrame n d) := by
  induction ns generalizing out k with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil]
    exact Function.iterate_fixed (by simp [writerStep, writerState]) k
  | cons n ns ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, List.flatMap_cons, writerStep_cons,
        ih _ _ (by simpa using hk)]
      simp [List.append_assoc]

private theorem writeVectors_encode (weights : List ℕ) (t : ℕ) :
    writeVectors (encodeNat t) (weights.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (covering weights t).2.1 := by
  let ns := weights.map encodeNat
  have hp : (weights.flatMap fun a => delimit (encodeNat a)) = ns.flatMap delimit := by
    simp only [ns, List.flatMap_def, List.map_map, Function.comp_def]
  have h : ns.length ≤ (ns.flatMap delimit).length := by
    rw [List.flatMap_def]
    exact length_le_length_flatten_delimit ns
  rw [hp]
  unfold writeVectors
  dsimp only
  rw [writer_iterate _ _ _ _ (by
    simp only [length_bitEncode_bits, writerState, List.length_append, length_delimit]
    omega)]
  simp only [writerState, afterFrame_delimit, List.nil_append]
  have hframe (a : ℕ) : delimit (bitEncode ([(a, t)] : List (ℕ × ℕ))) =
      vectorFrame (encodeNat a) (encodeNat t) := by
    change delimit (delimit (delimit (bitEncode a) ++ bitEncode t) ++ []) = _
    simp only [List.append_nil, BinaryNatEncoding.bitEncode_nat, vectorFrame]
  change _ = (((weights.map fun a => [(a, t)]).map bitEncode).map delimit).flatten
  simp only [ns, List.flatMap_def, List.map_map, Function.comp_def, hframe]

private def convert (x : Bits) : Bits :=
  if (firstFrame x).isEmpty then bitEncode (covering [1, 1] 1)
  else if (afterFrame x).isEmpty then []
  else delimit (encodeNat 1) ++
    (delimit (writeVectors (firstFrame x) (afterFrame x)) ++ encodeNat 2)

private theorem polyConvert : IsPolyTime convert :=
  polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst (bitEncode (covering [1, 1] 1)))
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst [])
      (polyPack (polyConst (encodeNat 1))
        (polyPack (polyWriteVectors polyFirstFrame polyAfterFrame) (polyConst (encodeNat 2)))))

private theorem convert_encodeSS (weights : List ℕ) (t : ℕ) (hne : weights ≠ []) :
    convert (encodeSS weights t) =
      bitEncode (if t = 0 then covering [1, 1] 1 else covering weights t) := by
  have ht : (encodeNat t).isEmpty = true ↔ t = 0 := by
    rw [List.isEmpty_iff, ← decodeNat_eq_zero_iff, decode_encodeNat]
  have hw : (weights.flatMap fun a => delimit (encodeNat a)).isEmpty = false := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.flatMap_cons]
    cases encodeNat a <;> rfl
  simp only [convert, encodeSS, firstFrame_delimit, afterFrame_delimit, ht, hw,
    Bool.false_eq_true, ↓reduceIte, writeVectors_encode]
  split
  · rfl
  · change _ = delimit (bitEncode (1 : ℕ)) ++
      (delimit (bitEncode (covering weights t).2.1) ++ bitEncode (2 : ℕ))
    simp only [BinaryNatEncoding.bitEncode_nat]

private def reduce : Bits → Bits := convert ∘ Partition.reduceToSubsetSum

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = dVectorCoveringDec (reduce x) := by
  classical
  unfold reduce Function.comp Partition.partitionDec Partition.reduceToSubsetSum
  cases hx : bitDecode (α := List ℕ) x with
  | none => rfl
  | some as =>
    by_cases hz : as.sum = 0
    · have hc : convert (encodeSS (as.map (· * 2)) as.sum) = bitEncode (covering [1, 1] 1) := by
        have hzero : encodeNat 0 = [] := rfl
        simp only [convert, encodeSS, firstFrame_delimit, hz, hzero, List.isEmpty_nil,
          ↓reduceIte]
      have hyes := (covering_iff [1, 1] 1 (by decide) (by decide)).mp
        ⟨[1], by decide, by decide⟩
      have hp : Partition.PartitionFeasible as := ⟨[], List.nil_sublist _, by simp [hz]⟩
      simp [hc, hp, dVectorCoveringDec, hyes]
    · have hne : as.map (· * 2) ≠ [] := by
        cases as with
        | nil => exact (hz rfl).elim
        | cons a as => simp
      have hs : (as.map (· * 2)).sum = 2 * as.sum := by
        simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
      rw [convert_encodeSS _ _ hne, ite_eq_right hz, Bool.eq_iff_iff]
      simp only [dVectorCoveringDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact (Partition.feasible_iff_doubled_sublist as).trans
        (covering_iff _ _ (Nat.pos_of_ne_zero hz) hs)

/-- **SAT reduces to D-VECTOR COVERING (list of vectors).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM D-VECTOR COVERING; Assmann,
Johnson, Kleitman and Leung (1984). -/
public theorem satDec_polyManyOneRed_dVectorCovering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dVectorCoveringDec := by
  have hp : Cslib.Complexity.PolyManyOneRed Partition.partitionDec dVectorCoveringDec :=
    ⟨reduce, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyConvert,
      reduce_correct⟩
  exact (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    |>.trans hp

end MetaMathlibExt.Complexity.NPComplete.DVectorCovering
