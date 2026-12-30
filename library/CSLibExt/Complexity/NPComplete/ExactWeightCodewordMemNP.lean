/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactWeightCodewordDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.ZMod.Basic

/-!
# EXACT-WEIGHT CODEWORD belongs to NP

A certificate is a list `C` of bits. It is read as the vector `x` over `ZMod 2`, with one entry for
each row of the matrix `A`, that is one exactly at the positions where `C` has the entry `true`
(`vectorOf`). The check `check i C` asks that the instance `i = (A, y, K)` is well formed (every
row of `A` as long as `y`, `0 < K` and `y` all zero), that `x` has exactly `K` ones, and that every
column of `A` has an even number of ones in the rows where `x` is one.

* `check_iff`: the check accepts `C` exactly when the instance is well formed, `x` has exactly `K`
  nonzero entries and `x A = y` over `ZMod 2`.
* `polyCheck`: the check is a raw polynomial-time map on decoded instances and certificates.
* `exactWeightCodeword_mem_NP`: EXACT-WEIGHT CODEWORD belongs to NP. A yes-instance whose canonical
  encoding has `m` bits has an accepted certificate of encoded length at most `3 m`, with one bit
  for each row of `A`. The shared typed verifier theorem
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles decoding.
* `natCodes`, and the scan given by `vertStep` and `vertFinish`: passes over raw bit strings, for
  verifiers that read their input as bits. On a raw list that decodes to a list of numbers,
  `natCodes` gives the canonical codes of the numbers, one frame each (`natCodes_eq`). From the
  state `(false, false, none)`, the scan copies the payload of the first frame of a raw pair and
  appends `true` when that payload ends with `false` (`scan_vertStep_frame`, `scan_vertStep_done`).

Adapted code: `vertStep`, `vertFinish`, `scan_vertStep_done` and `scan_vertStep_frame` follow
`idxStep`, `idxFinish`, `scan_idxStep_done` and `scan_idxStep_frame` of
`CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword

open MetaMathlibExt BitstringEncoding Computability Matrix
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open DecodingOfLinearCodes (DecodingOfLinearCodesInstance coeffMatrix target)

/-! ### The check on decoded instances -/

/-- The vector over `ZMod 2` with `n` entries that is one exactly at the positions below `n` where
the list `C` has the entry `true`. -/
private def vectorOf (C : List Bool) (n : ℕ) : Fin n → ZMod 2 :=
  fun r => if C.getD r false then 1 else 0

/-- The check of a list `C` of bits against an instance `(A, y, K)`: the instance is well formed,
exactly `K` positions of rows of `A` are positions where `C` has the entry `true`, and for every
column `c` below the length of `y`, an even number of the rows at these positions have the entry
`true` in column `c`. -/
private def check (i : DecodingOfLinearCodesInstance) (C : List Bool) : Bool :=
  let R := (List.range i.1.length).filter fun r => C.getD r false
  i.1.all (fun row => decide (row.length = i.2.1.length)) && decide (0 < i.2.2) &&
    i.2.1.all (fun b => !b) && decide (R.length = i.2.2) &&
    (List.range i.2.1.length).all fun c =>
      decide ((R.filter fun r => (i.1.getD r []).getD c false).length % 2 = 0)

attribute [local fun_prop] BinaryNatGcd.mod2 in
private theorem polyCheck :
    PolyRaw (fun z : DecodingOfLinearCodesInstance × List Bool => check z.1 z.2) := by
  unfold check
  fun_prop

/-! ### Soundness and completeness -/

-- The numbers below `n` that satisfy `p` are as many as the elements of `Fin n` that satisfy `p`.
private theorem length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter fun r : Fin n => p r = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun r => if p r = true then 1 else 0),
    ← Finset.card_filter]
  rfl

-- The check accepts `C` exactly when the instance `(A, y, K)` is well formed and the vector
-- `x = vectorOf C n`, for the number `n` of rows of `A`, has exactly `K` nonzero entries and
-- satisfies `x ᵥ* A = y` over `ZMod 2`.
private theorem check_iff (i : DecodingOfLinearCodesInstance) (C : List Bool) :
    check i C = true ↔ WellFormed i ∧ hammingNorm (vectorOf C i.1.length) = i.2.2 ∧
      vectorOf C i.1.length ᵥ* coeffMatrix i = target i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.filter_filter, length_filter_range, WellFormed, DecodingOfLinearCodes.WellFormed,
    Bool.not_eq_eq_eq_not, Bool.not_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hy =>
    and_congr ?_ ?_
  · simp [hammingNorm, vectorOf, show (1 : ZMod 2) ≠ 0 by decide]
  · rw [funext_iff, Fin.forall_iff]
    refine forall₂_congr fun c hc => ?_
    have hyc : i.2.1.getD c false = false := by
      rw [List.getD_eq_getElem _ _ hc]
      exact hy _ (List.getElem_mem hc)
    simp only [vecMul, dotProduct, coeffMatrix, target, hyc, vectorOf, ite_zero_mul_ite_zero,
      mul_one, Finset.sum_boole, Bool.false_eq_true, ite_false, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero, and_comm]

/-! ### Canonical codes on raw bit strings -/

open KAnonymity (natStep natFinish)

-- The canonical codes of the entries of a raw list of binary naturals, one frame each.
def natCodes (xs : List Bool) : List Bool :=
  FrameMap.frameMap natStep natFinish none xs

-- The scan of a raw pair `δ(p) ++ r`: it copies the payload `p` of the first frame, ignores what
-- follows, and appends `true` when `p` ends with `false`. The state records whether the frame is
-- over, whether a payload bit is due, and the last payload bit read.
def vertStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, s), _ => ((true, s), [])
  | (false, true, _), e => ((false, false, some e), [e])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, l), [])

def vertFinish : Bool × Bool × Option Bool → List Bool
  | (_, _, l) => if l = some false then [true] else []

theorem natCodes_eq {Ip : List Bool} {I : List ℕ} (h : bitDecode Ip = some I) :
    natCodes Ip = (I.map fun j => delimit (encodeNat j)).flatten := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hps, natCodes, FrameMap.frameMap_frames]
  simp only [KAnonymity.scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    List.map_map, Function.comp_def]

-- Once the frame is over, the scan reads the rest of the input without output.
theorem scan_vertStep_done (s : Bool × Option Bool) :
    ∀ rest, scan vertStep vertFinish (true, s) rest = vertFinish (true, s)
  | [] => rfl
  | _ :: rest => by simpa [scan, vertStep] using scan_vertStep_done s rest

-- On a complete frame, the scan copies its payload and remembers its last bit.
theorem scan_vertStep_frame (q rest : List Bool) (l : Option Bool) :
    scan vertStep vertFinish (false, false, l) (delimit q ++ rest) =
      q ++ scan vertStep vertFinish (true, false, q.getLast?.or l) rest := by
  induction q generalizing l with
  | nil => simp [delimit, scan, vertStep]
  | cons e q ih =>
    simp only [delimit, List.cons_append, scan, vertStep, List.nil_append, ih]
    cases q with
    | nil => simp
    | cons b bs =>
      cases hz : (b :: bs).getLast? with
      | none => simp at hz
      | some z => simp [List.getLast?_cons_cons, hz]

/-! ### Membership in NP -/

/-- **EXACT-WEIGHT CODEWORD belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem exactWeightCodeword_mem_NP :
    exactWeightCodewordDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ExactWeightCodewordFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    ?_ polyCheck ?_ (Polynomial.C 3 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := DecodingOfLinearCodesInstance) x <;>
      simp [exactWeightCodewordDec, h]
  · intro i C h
    obtain ⟨hw, hK, hA⟩ := (check_iff i C).mp h
    exact ⟨hw, _, hK, hA⟩
  · rintro i ⟨hw, x, hK, hA⟩
    have hx : vectorOf (List.ofFn fun r => decide (x r ≠ 0)) i.1.length = x := by
      funext r
      have hz : ∀ a : ZMod 2, (if decide (a ≠ 0) then 1 else 0) = a := by decide
      rw [vectorOf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      exact hz (x r)
    refine ⟨List.ofFn fun r => decide (x r ≠ 0), (check_iff i _).mpr ?_, ?_⟩
    · rw [hx]
      exact ⟨hw, hK, hA⟩
    · have := PolyRaw.length_le_encode_list i.1
      simp only [length_bitEncode_bits, List.length_ofFn, PolyRaw.encode_prod, List.length_append,
        length_delimit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

end MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword
