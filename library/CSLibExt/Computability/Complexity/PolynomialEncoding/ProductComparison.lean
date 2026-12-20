/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Comparing products of binary naturals in polynomial time

`polyNatMulLe` checks a cross-product inequality on raw binary payloads. The first field of the
PARTITION reduction to SUBSET-SUM gives addition. A bounded loop reads the multiplier from the
low end, doubling the multiplicand at each step. It keeps the partial product **plus** the current
multiplicand, so adding the multiplicand increases the accumulator's bit length by at most one.
Comparing two products needs no subtraction: add each final offset to the opposite side.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.NPComplete.Partition
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp.EmitSS (bitsVal_cons bitsVal_nil)

private theorem polyPlus {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => encodeNat (decodeNat (a s) + decodeNat (b s)) := by
  have hp := ((polyPack ha (hb.comp polyDelimit)).comp
    MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert hp using 1
  funext s
  have h : bitDecode (α := List ℕ) (delimit (a s) ++ delimit (b s)) =
      some [decodeNat (a s), decodeNat (b s)] := by
    rw [decode_list_nat, show delimit (a s) ++ delimit (b s) =
      ([a s, b s].map delimit).flatten by simp, undelimitBlocks_flatten_delimit]
    rfl
  simp [reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]

private def state (x : List Bool) (y z : ℕ) :=
  delimit x ++ (delimit (encodeNat y) ++ encodeNat z)

private def factor (s : List Bool) := firstFrame (afterFrame s)

private def accum (s : List Bool) := afterFrame (afterFrame s)

-- Guard the length invariant even on states not reached by the multiplication algorithm.
private def advance (s : List Bool) : List Bool :=
  let y := decodeNat (factor s)
  let z := decodeNat (accum s)
  if z < y then s else
    state (firstFrame s).tail (y + y) (if (firstFrame s).headD false then z + y + y else z + y)

private theorem polyAdvance : IsPolyTime advance := by
  have hy := polyAfterFrame.comp polyFirstFrame
  have hz := polyAfterFrame.comp polyAfterFrame
  have hadd := polyPlus hz hy
  have hadd' := polyPlus hadd hy
  simp only [decode_encodeNat] at hadd'
  have hid : IsPolyTime (fun s : List Bool => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyIte (polyNatLt hz hy) hid (polyPack (polyFirstFrame.comp polyTail)
    (polyPack (polyPlus hy hy) (polyIte (polyHead polyFirstFrame) hadd' hadd)))
  convert h using 1
  funext s
  simp only [advance, state, factor, accum, Function.comp_apply, decide_eq_true_eq,
    apply_ite encodeNat]

private theorem decodeSize (b : List Bool) : (decodeNat b).size ≤ b.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le b

private theorem advanceBound (s : List Bool) :
    (bitEncode (advance s)).length ≤ (bitEncode s).length + 30 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have h₁ := length_frames s
  have h₂ : 2 * (factor s).length + (accum s).length ≤ (afterFrame s).length :=
    length_frames _
  have hy := Nat.size_le.mp (decodeSize (factor s))
  have hz := Nat.size_le.mp (decodeSize (accum s))
  simp only [advance]
  split
  · omega
  next h =>
    have hd : (decodeNat (factor s) + decodeNat (factor s)).size ≤ (factor s).length + 2 := by
      rw [Nat.size_le, pow_succ]; omega
    have ha : (if (firstFrame s).headD false then
        decodeNat (accum s) + decodeNat (factor s) + decodeNat (factor s)
        else decodeNat (accum s) + decodeNat (factor s)).size ≤ (accum s).length + 3 := by
      rw [Nat.size_le, pow_succ, pow_succ]; split <;> omega
    simp only [state, List.length_append, length_delimit, List.length_tail,
      BinaryNatEncoding.length_encodeNat]
    omega

-- On exit, `accum - factor` is the original difference plus the product.
private theorem advanceCorrect (x : List Bool) (y z k : ℕ) (hy : y ≤ z) (hk : x.length ≤ k) :
    let t := advance^[k] (state x y z)
    decodeNat (accum t) + y = z + bitsVal x * y + decodeNat (factor t) := by
  induction k generalizing x y z with
  | zero =>
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, accum, factor, state, firstFrame_delimit, afterFrame_delimit]
  | succ k ih =>
    let z' := if x.headD false then z + y + y else z + y
    have he : advance (state x y z) = state x.tail (y + y) z' := by
      simp [advance, factor, accum, state, firstFrame_delimit, afterFrame_delimit,
        not_lt.mpr hy, z']
    rw [Function.iterate_succ_apply, he]
    have hi := ih x.tail (y + y) z' (by unfold z'; split <;> omega)
      (by rw [List.length_tail]; omega)
    have hv : z' + bitsVal x.tail * (y + y) = z + bitsVal x * y + y := by
      cases x with
      | nil => simp [z']
      | cons b x => cases b <;> simp [z', bitsVal_cons] <;> ring
    rw [hv] at hi
    dsimp only at hi ⊢
    omega

private def run (a b : List Bool) : List Bool :=
  let s := state (normalizeNat a) (decodeNat b) (decodeNat b)
  advance^[(bitEncode s).length + 1] s

private theorem polyRun {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => run (a s) (b s) := by
  have hn := hb.comp NormalizeMachine.isPolyTime_normalizeNat
  have h : IsPolyTime fun s => encodeNat (decodeNat (b s)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using hn
  exact (polyPack (ha.comp NormalizeMachine.isPolyTime_normalizeNat) (polyPack h h)).comp
    (polyAdvance.iterate 30 advanceBound)

private theorem run_eq (a b : List Bool) :
    decodeNat (accum (run a b)) = decodeNat a * decodeNat b + decodeNat (factor (run a b)) := by
  let s := state (normalizeNat a) (decodeNat b) (decodeNat b)
  have hk : (normalizeNat a).length ≤ (bitEncode s).length + 1 := by
    simp only [s, length_bitEncode_bits, state, List.length_append, length_delimit]; omega
  have h := advanceCorrect _ _ _ _ (le_refl (decodeNat b)) hk
  change decodeNat (accum (run a b)) + decodeNat b = decodeNat b +
    bitsVal (normalizeNat a) * decodeNat b + decodeNat (factor (run a b)) at h
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat] at h
  omega

/-- **Comparing binary products.** Given four polynomial-time maps on bit strings, testing
whether the product of the first two decoded naturals is at most the product of the last two
is polynomial-time. The payloads need not be canonical. -/
public theorem polyNatMulLe {a b c d : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => decide (decodeNat (a s) * decodeNat (b s) ≤
      decodeNat (c s) * decodeNat (d s)) := by
  have hf : IsPolyTime factor := polyAfterFrame.comp polyFirstFrame
  have hz : IsPolyTime accum := polyAfterFrame.comp polyAfterFrame
  have h₁ := polyRun ha hb
  have h₂ := polyRun hc hd
  have h := polyNotB (polyNatLt (polyPlus (h₂.comp hz) (h₁.comp hf))
    (polyPlus (h₁.comp hz) (h₂.comp hf)))
  convert h using 1
  funext s
  simp only [Function.comp_apply, decode_encodeNat, run_eq, ← decide_not, not_lt]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

end Cslib.Complexity.PolynomialEncoding.FrameLoop
