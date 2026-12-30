/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MatrixCoverDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# SAT reduces to MATRIX COVER

For a PARTITION list `a`, take the outer product `a aᵀ` and bound zero. Its quadratic form
is the square of the signed sum, so the matrix works even for repeated weights and zeros.
We use the SAT to SUBSET-SUM reduction followed by the total map to canonical PARTITION
instances. The matrix is written by two nested maps over frames; the same loop implements
binary multiplication by emitting the shifted summands before adding them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCover

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyEncode)
open Cslib.Complexity.Karp.VetoManipulation (sumBits isPolyTime_sumBits sumBits_flatten)
open Cslib.Complexity.Karp.EmitSS MetaMathlibExt.TM2Recursive

/-! ### Mapping a polynomial-time operation over frames with a unary index -/

-- Consume one bit of each word until the first is exhausted.
private def trimStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => (b s).drop (a s).length) := by
  have hs : IsPolyTime trimStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime bitEncode⟩
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hit := hs.iterate 3 fun s => by
    have := length_frames s
    simp only [length_bitEncode_bits, trimStep]
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      omega
  have run (u v : Bits) (k : ℕ) (hk : u.length ≤ k) :
      afterFrame (trimStep^[k] (delimit u ++ v)) = v.drop u.length := by
    induction u generalizing v k with
    | nil =>
      have fix : trimStep (delimit [] ++ v) = delimit [] ++ v := by simp [trimStep]
      rw [Function.iterate_fixed fix]
      simp
    | cons b u ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        simp only [trimStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
        rw [ih _ _ (by simpa using hk), List.drop_tail]
  convert ((polyPack ha hb).comp hit).comp polyAfterFrame using 2 with s
  apply Eq.symm
  apply run
  simp only [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private def buffer (c i xs out pad : Bits) : Bits :=
  delimit c ++ (delimit i ++ (delimit xs ++ (delimit out ++ pad)))

private def output (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))

-- Charge the framed output against preallocated space. This bounds the growth of a step
-- even on arbitrary bit strings that do not encode a reachable state.
private def emitStep (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let i := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  let pad := afterFrame (afterFrame (afterFrame (afterFrame s)))
  let chunk := f (delimit c ++ (delimit i ++ firstFrame xs))
  let rest := pad.drop (delimit chunk).length
  if xs.isEmpty then s else if rest.isEmpty then s else
    buffer c (false :: i) (afterFrame xs) (output s ++ chunk) rest

private theorem polyEmitStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (emitStep f) := by
  have hId : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ha := polyAfterFrame
  have h₂ := ha.comp ha
  have h₃ := h₂.comp ha
  have hi := ha.comp polyFirstFrame
  have hx := h₂.comp polyFirstFrame
  have hc := (polyPack polyFirstFrame (polyPack hi (hx.comp polyFirstFrame))).comp hf
  have hr := polyDrop (hc.comp polyDelimit) (h₃.comp ha)
  exact polyIte (hx.comp polyIsEmpty) hId (polyIte (hr.comp polyIsEmpty) hId
    (polyPack polyFirstFrame (polyPack (polyAppend (polyConst [false]) hi)
      (polyPack (hx.comp ha) (polyPack (polyAppend (h₃.comp polyFirstFrame) hc) hr)))))

private theorem emit_length (f : Bits → Bits) (s : Bits) :
    (emitStep f s).length ≤ s.length + 6 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  have h₃ := length_frames (afterFrame (afterFrame (afterFrame s)))
  have hx := length_afterFrame_le (firstFrame (afterFrame (afterFrame s)))
  unfold emitStep
  dsimp only
  split
  · omega
  split
  · omega
  next h =>
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff] at h
    simp only [buffer, output, List.length_append, length_delimit, List.length_cons,
      List.length_drop] at h ⊢
    omega

open EqualCardinalityPartition (frames)

private def chunks (f : Bits → Bits) (c : Bits) (i : ℕ) (ps : List Bits) : Bits :=
  (ps.mapIdx fun j p => f (delimit c ++ (delimit (List.replicate (i + j) false) ++ p))).flatten

private theorem emit_run {f : Bits → Bits} {q : Polynomial ℕ}
    (hq : ∀ s, (delimit (f s)).length ≤ q.eval s.length) (c : Bits) (n : ℕ)
    (ps : List Bits) (i k : ℕ) (out pad : Bits) (hk : ps.length ≤ k)
    (hn : (delimit c).length + i + (frames ps).length ≤ n)
    (hp : ps.length * q.eval (2 * n + 1) < pad.length) :
    output ((emitStep f)^[k] (buffer c (List.replicate i false) (frames ps) out pad)) =
      out ++ chunks f c i ps := by
  induction ps generalizing i k out pad with
  | nil =>
    have fix (j : Bits) : emitStep f (buffer c j (frames []) out pad) =
        buffer c j (frames []) out pad := by
      simp [emitStep, buffer, frames]
    rw [Function.iterate_fixed (fix _)]
    simp [output, buffer, chunks]
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let arg := delimit c ++ (delimit (List.replicate i false) ++ p)
      have fr : frames (p :: ps) = delimit p ++ frames ps := rfl
      rw [fr, List.length_append, length_delimit p] at hn
      have cost : (delimit (f arg)).length ≤ q.eval (2 * n + 1) := by
        apply (hq arg).trans
        apply TM2Composition.eval_mono
        simp only [arg, List.length_append, length_delimit, List.length_replicate] at hn ⊢
        omega
      rw [List.length_cons, Nat.succ_mul] at hp
      let rest := pad.drop (delimit (f arg)).length
      have hrest : ps.length * q.eval (2 * n + 1) < rest.length := by
        simp only [rest, List.length_drop]
        omega
      have ne : rest.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, Ne, ← List.length_eq_zero_iff]; omega
      have hne : (delimit p ++ frames ps).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, Ne, ← List.length_eq_zero_iff, List.length_append,
          length_delimit]; omega
      have step : emitStep f (buffer c (List.replicate i false) (frames (p :: ps)) out pad) =
          buffer c (List.replicate (i + 1) false) (frames ps) (out ++ f arg) rest := by
        simp only [emitStep, output, buffer, fr, firstFrame_delimit, afterFrame_delimit, hne,
          List.replicate_succ, Bool.false_eq_true, ↓reduceIte]
        exact ite_eq_right (show ¬rest.isEmpty = true by simp [ne])
      rw [Function.iterate_succ_apply, step, ih _ _ _ _ (by simpa using hk) (by omega) hrest]
      simp [chunks, arg, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

-- On input of length n there are at most n frames. The extra unary index keeps each call
-- to f within 2n + 1 bits, so n copies of its output bound plus one spare bit suffice.
private theorem mapFrames {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ c ps, g (delimit c ++ frames ps) = chunks f c 0 ps := by
  obtain ⟨q, hq⟩ := (hf.comp polyDelimit).length_bound
  let budget : Polynomial ℕ := Polynomial.X * q.comp (2 * Polynomial.X + 1) + 1
  let init (s : Bits) := buffer (firstFrame s) [] (afterFrame s) []
    (List.replicate (budget.eval s.length) false)
  have hi : IsPolyTime init := polyPack polyFirstFrame (polyPack (polyConst [])
    (polyPack polyAfterFrame (polyPack (polyConst []) (polySize budget))))
  have hit := (polyEmitStep hf).iterate 18 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := emit_length f s
    omega
  refine ⟨_, (hi.comp hit).comp (((polyAfterFrame.comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame), fun c ps => ?_⟩
  let n := (delimit c ++ frames ps).length
  have hlen : ps.length ≤ (frames ps).length := by
    clear n
    induction ps with
    | nil => exact le_rfl
    | cons p ps ih =>
      change (p :: ps).length ≤ (delimit p ++ frames ps).length
      rw [List.length_cons, List.length_append, length_delimit]; omega
  have hn : ps.length ≤ n := by unfold n; rw [List.length_append]; omega
  change output ((emitStep f)^[(_ + 1)] (init (delimit c ++ frames ps))) = _
  simp only [init, firstFrame_delimit, afterFrame_delimit]
  apply emit_run (q := q) hq c n ps 0 _ [] _
  · simp only [length_bitEncode_bits, buffer, List.length_append, length_delimit]; omega
  · simp [n]
  · simp only [List.length_replicate, budget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hn)

private theorem mapEncoded {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (op : α → ℕ → β → γ) {f : Bits → Bits} (hf : IsPolyTime f)
    (he : ∀ a i b, f (delimit (bitEncode a) ++
      (delimit (List.replicate i false) ++ bitEncode b)) = bitEncode (op a i b)) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ a bs,
      g (delimit (bitEncode a) ++ bitEncode bs) = bitEncode (List.mapIdx (op a) bs) := by
  obtain ⟨g, hg, eq⟩ := mapFrames (hf.comp polyDelimit)
  refine ⟨g, hg, fun a bs => ?_⟩
  change g (delimit (bitEncode a) ++ frames (bs.map bitEncode)) = _
  rw [eq]
  have aux (i : ℕ) : chunks (delimit ∘ f) (bitEncode a) i (bs.map bitEncode) =
      bitEncode (bs.mapIdx fun j b => op a (i + j) b) := by
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.mapIdx_cons]
      have hc (x : γ) (xs : List γ) : bitEncode (x :: xs) =
          delimit (bitEncode x) ++ bitEncode xs := rfl
      rw [hc]
      simp only [chunks, List.mapIdx_cons, List.flatten_cons, Function.comp_apply, he]
      apply congrArg (delimit (bitEncode (op a (i + 0) b)) ++ ·)
      simpa only [chunks, Function.comp_apply, he, Nat.add_assoc, Nat.add_comm 1] using ih (i + 1)
  simpa using aux 0

/-! ### Shift-and-add multiplication of binary weights -/

private theorem addWeights (as : List ℕ) : sumBits (bitEncode as) = encodeNat as.sum := by
  change sumBits (frames (as.map encodeNat)) = _
  rw [frames, sumBits_flatten, List.map_map]
  simp [Function.comp_def, decode_encodeNat]

private def digitProduct (a i : ℕ) (b : Bool) := if b then 2 ^ i * a else 0

private def shiftBits (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then [] else
    if (afterFrame (afterFrame s)).headD false then
      firstFrame (afterFrame s) ++ firstFrame s else []

private theorem shift_correct (a i : ℕ) (b : Bool) :
    shiftBits (delimit (bitEncode a) ++ (delimit (List.replicate i false) ++ bitEncode b)) =
      bitEncode (digitProduct a i b) := by
  have hb : bitEncode b = [b] := rfl
  simp only [shiftBits, firstFrame_delimit, afterFrame_delimit, hb, List.headD_cons,
    BinaryNatEncoding.bitEncode_nat, digitProduct]
  by_cases h : encodeNat a = []
  · have ha := bitsVal_encodeNat a
    rw [h, bitsVal_nil] at ha
    subst a
    simp only [mul_zero, ite_self]
    rfl
  rw [List.isEmpty_eq_false_iff.mpr h]
  cases b with
  | false => rfl
  | true =>
    have he := encodeNat_bitsVal (List.replicate i false ++ encodeNat a) (by
      rw [List.getLast?_append_of_ne_nil _ h]
      exact encodeNat_getLast a)
    rw [bitsVal_append, bitsVal_eq_zero (by simp), List.length_replicate,
      bitsVal_encodeNat, zero_add] at he
    exact he.symm

private theorem sum_digits (a : ℕ) (bs : Bits) (i : ℕ) :
    (bs.mapIdx (fun j => digitProduct a (i + j))).sum = 2 ^ i * a * bitsVal bs := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    rw [List.mapIdx_cons, List.sum_cons, bitsVal_cons, Nat.add_zero]
    have ht : (bs.mapIdx fun j => digitProduct a (i + (j + 1))).sum =
        2 ^ (i + 1) * a * bitsVal bs := by
      simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (i + 1)
    rw [ht, pow_succ]
    cases b <;> simp [digitProduct] <;> ring

private theorem multiplyWeights :
    ∃ m : Bits → Bits, IsPolyTime m ∧ ∀ a b : ℕ,
      m (delimit (bitEncode a) ++ bitEncode b) = bitEncode (a * b) := by
  have hs : IsPolyTime shiftBits := polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst [])
    (polyIte (polyHead (polyAfterFrame.comp polyAfterFrame))
      (polyAppend (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) (polyConst []))
  obtain ⟨g, hg, eq⟩ := mapEncoded digitProduct hs shift_correct
  refine ⟨_, ((polyPack polyFirstFrame (polyAfterFrame.comp polyEncode)).comp hg).comp
    isPolyTime_sumBits, fun a b => ?_⟩
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, eq, addWeights]
  have h := sum_digits a (encodeNat b) 0
  simp only [Nat.zero_add, pow_zero, one_mul, bitsVal_encodeNat] at h
  exact congrArg encodeNat h

/-! ### Writing the outer product and its dimension -/

private def outer (as : List ℕ) : MatrixCoverInstance :=
  (as.length, as.map (fun a => as.map (a * ·)), (0, 0))

private theorem writeOuter : ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ as : List ℕ,
    g (bitEncode as) = bitEncode (outer as) := by
  have ignoreIndex {α : Type} (g : ℕ → α) (as : List ℕ) :
      as.mapIdx (fun _ a => g a) = as.map g := by
    apply List.ext_getElem <;> simp
  obtain ⟨m, hm, mul⟩ := multiplyWeights
  have ha := polyAfterFrame.comp polyAfterFrame
  obtain ⟨r, hr, row⟩ := mapEncoded (fun (a : ℕ) _ (b : ℕ) => a * b)
    ((polyPack polyFirstFrame ha).comp hm) (by
      intro a i b
      simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, mul])
  obtain ⟨t, ht, table⟩ := mapEncoded (fun (as : List ℕ) _ (a : ℕ) => as.map (a * ·))
    ((polyPack ha polyFirstFrame).comp hr) (by
      intro as i a
      simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, row, ignoreIndex])
  let one := delimit (encodeNat 1)
  have hlen : IsPolyTime (marks one) := polyBlocks _ _ _
  have hId : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyPack (hlen.comp isPolyTime_sumBits) (polyPack ((polyPack hId hId).comp ht)
    (polyConst (bitEncode ((0, 0) : ℕ × ℕ)))), fun as => ?_⟩
  have len : sumBits (marks one (bitEncode as)) = encodeNat as.length := by
    change sumBits (marks one (frames (as.map encodeNat))) = _
    rw [frames, marks_frames, List.length_map]
    have h := sumBits_flatten (List.replicate as.length (encodeNat 1))
    simpa only [List.map_replicate, decode_encodeNat, List.sum_replicate, smul_eq_mul, mul_one]
      using h
  simp only [Function.comp_apply, table, len, ignoreIndex]
  rfl

/-! ### The quadratic form detects a balanced sublist -/

private def balance (as : List ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range as.length, (as.getD j 0 : ℤ) * f j

private theorem balance_cons (a : ℕ) (as : List ℕ) (f : ℕ → ℤ) :
    balance (a :: as) f = balance as (fun j => f (j + 1)) + a * f 0 := by
  simp only [balance, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
    List.getD_cons_zero]

-- A positive sign chooses an occurrence for the sublist, a negative sign skips it.
private theorem balances (as : List ℕ) (z : ℤ) :
    (∃ f : ℕ → ℤ, (∀ j < as.length, f j = 1 ∨ f j = -1) ∧ balance as f = z) ↔
      ∃ s : List ℕ, s.Sublist as ∧ 2 * (s.sum : ℤ) - as.sum = z := by
  induction as generalizing z with
  | nil => simp [balance]
  | cons a as ih =>
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨s, hs, he⟩ := (ih (balance as (fun j => f (j + 1)))).mp
        ⟨_, fun j hj => hf (j + 1) (by simpa), rfl⟩
      rw [balance_cons, ← he]
      rcases hf 0 (by simp) with h | h
      · exact ⟨a :: s, hs.cons_cons a, by simp [h]; omega⟩
      · exact ⟨s, hs.cons a, by simp [h]; omega⟩
    · rintro ⟨s, hs, rfl⟩
      have extend (r : List ℕ) (hr : r.Sublist as) (e : ℤ) (he : e = 1 ∨ e = -1) :
          ∃ f : ℕ → ℤ, (∀ j < (a :: as).length, f j = 1 ∨ f j = -1) ∧
            balance (a :: as) f = 2 * (r.sum : ℤ) - as.sum + a * e := by
        obtain ⟨g, hg, eq⟩ := (ih _).mpr ⟨r, hr, rfl⟩
        refine ⟨fun j => Nat.casesOn j e g, ?_, ?_⟩
        · rintro (_ | j) hj
          · exact he
          · exact hg j (by simpa using hj)
        · rw [balance_cons]
          exact congrArg (· + a * e) eq
      rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, h⟩
      · convert extend s h (-1) (Or.inr rfl) using 5
        simp
        omega
      · convert extend r h 1 (Or.inl rfl) using 5
        simp
        omega

private theorem energy (as : List ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.range as.length, ∑ c ∈ Finset.range as.length,
      (((outer as).2.1.getD r []).getD c 0 : ℤ) * f r * f c = (balance as f) ^ 2 := by
  rw [balance, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun c hc => ?_
  simp [outer, Finset.mem_range.mp hr, Finset.mem_range.mp hc]
  ring

private theorem outer_correct (as : List ℕ) :
    Partition.partitionDec (bitEncode as) = matrixCoverDec (bitEncode (outer as)) := by
  have hw : WellFormed (outer as) := by simp [WellFormed, outer]
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [matrixCoverDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  change Partition.PartitionFeasible as ↔ ∃ f : ℕ → ℤ,
    (∀ j < as.length, f j = 1 ∨ f j = -1) ∧
      ∑ r ∈ Finset.range as.length, ∑ c ∈ Finset.range as.length,
        (((outer as).2.1.getD r []).getD c 0 : ℤ) * f r * f c ≤ (0 : ℤ) - 0
  have hz (z : ℤ) : z ^ 2 ≤ 0 ↔ z = 0 := by
    exact ⟨fun h => mul_self_eq_zero.mp ((sq z).symm.trans (le_antisymm h (sq_nonneg z))),
      by rintro rfl; simp⟩
  simp only [energy, sub_zero, hz, balances, Partition.PartitionFeasible]
  exact exists_congr fun s => and_congr_right fun _ => by omega

/-- **SAT reduces to MATRIX COVER (with `≤ K`).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), p. 282, [MS13], which prints `≥
K`; the `≤ K` question is the one its cited MAX CUT transformation proves NP-hard, as in
McCulloch's discussion of MS13. -/
public theorem satDec_polyManyOneRed_matrixCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matrixCoverDec := by
  obtain ⟨g, hg, eq⟩ := writeOuter
  apply (Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨g ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hg, fun x => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply, Partition.reduceFromSubsetSum]
  split <;> rw [eq, outer_correct]

end MetaMathlibExt.Complexity.NPComplete.MatrixCover
