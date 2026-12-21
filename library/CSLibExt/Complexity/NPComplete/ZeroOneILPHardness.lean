/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroOneILPDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-!
# SAT reduces to 0-1 integer programming

The reduction from VERTEX-COVER to SUBSET-SUM always emits a valid encoding, even on
malformed inputs. On that range we replace the subset-sum equality by two opposite
inequalities. Each item position gives a variable, so equal weights remain independent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

open BitstringEncoding Computability Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)

private def systemOf (as : List ℕ) (t : ℕ) : ZeroOneILPInstance :=
  (as.length, [as.map (·, 0), as.map (0, ·)], [(t, 0), (0, t)])

-- Evaluate either signed row against the same mask, including the empty mask.
private theorem signedRow (f : ℕ → ℕ × ℕ) (s : ℤ)
    (hf : ∀ a, ((f a).1 : ℤ) - (f a).2 = s * a) (as : List ℕ) (w : List Bool) :
    (Finset.range as.length).sum (fun j =>
      ((((as.map f).getD j (0, 0)).1 : ℤ) - ((as.map f).getD j (0, 0)).2) *
        (if w.getD j false then (1 : ℤ) else 0)) = s * (SSVerify.pick as w).sum := by
  induction as generalizing w with
  | nil => simp [SSVerify.pick]
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ', SSVerify.sum_pick_cons, Nat.cast_add,
      mul_add, add_comm]
    congr 1
    · cases w with
      | nil => simp
      | cons b w => cases b <;> simp [hf]
    · rw [← ih w.tail]
      apply Finset.sum_congr rfl
      intro j _
      cases w <;> simp

private theorem feasible_iff (as : List ℕ) (t : ℕ) :
    ZeroOneILPFeasible (systemOf as t) ↔ ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  have pos := signedRow (·, 0) 1 (by simp) as
  have neg := signedRow (0, ·) (-1) (by simp) as
  constructor
  · rintro ⟨w, _, h⟩
    have hp := h 0 (by simp [systemOf])
    have hn := h 1 (by simp [systemOf])
    simp only [systemOf, List.getD_cons_zero, List.getD_cons_succ, pos, neg] at hp hn
    exact ⟨_, SSVerify.pick_sublist as w, by omega⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨w, hw, he⟩ := SSVerify.exists_pick hl
    refine ⟨w, hw, fun r hr => ?_⟩
    change r < 2 at hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      simp only [systemOf, List.getD_cons_zero, List.getD_cons_succ, pos, neg, he] <;> omega

/-! ## Transcoding the framed binary numbers -/

-- Each input frame becomes a frame holding a pair. The first field of a pair
-- needs an extra layer of delimiters, whereas the second is the raw suffix.
private def positiveRow :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private def negativeRow := blocks [true, false] (fun b => [true, b]) (fun _ => [false])

private theorem rows_encode (as : List ℕ) :
    positiveRow (bitEncode as) = bitEncode (as.map (·, (0 : ℕ))) ∧
    negativeRow (bitEncode as) = bitEncode (as.map ((0 : ℕ), ·)) := by
  induction as with
  | nil => exact ⟨blocks_nil .., blocks_nil ..⟩
  | cons a as ih =>
    unfold positiveRow negativeRow at ih ⊢
    simp only [List.map_cons, bitEncode_cons, blocks_frame, ih.1, ih.2]
    constructor
    · change _ = delimit (delimit (encodeNat a) ++ []) ++ _
      simp [delimit_eq, List.flatMap_append, List.flatMap_assoc, List.append_assoc]
    · change _ = delimit (false :: encodeNat a) ++ _
      simp [delimit, delimit_eq, List.append_assoc]

private def encodeSystem (x : List Bool) : List Bool :=
  let items := field false true x
  let target := delimit (field true false x)
  delimit (encodeNat (FrameMap.frameMarks items).length) ++
    (delimit (delimit (positiveRow items) ++ delimit (negativeRow items)) ++
      (positiveRow target ++ negativeRow target))

private theorem encodeSystem_encodeSS (as : List ℕ) (t : ℕ) :
    encodeSystem (encodeSS as t) = bitEncode (systemOf as t) := by
  have items : bitEncode as = as.flatMap fun a => delimit (encodeNat a) := bitEncode_eq_flatMap as
  have count : (FrameMap.frameMarks (bitEncode as)).length = as.length := by
    change (FrameMap.frameMarks ((as.map bitEncode).map delimit).flatten).length = _
    rw [FrameMap.frameMarks_frames, List.length_replicate, List.length_map]
  have target : delimit (encodeNat t) = bitEncode [t] := by
    rw [bitEncode_cons]
    exact (List.append_nil _).symm
  rw [encodeSS, ← items]
  simp only [encodeSystem, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, count, (rows_encode as).1, (rows_encode as).2]
  rw [target, (rows_encode [t]).1, (rows_encode [t]).2]
  change _ = delimit (encodeNat as.length) ++
    (delimit (bitEncode [as.map (·, (0 : ℕ)), as.map (0, ·)]) ++
      bitEncode [(t, (0 : ℕ)), (0, t)])
  simp only [List.map_cons, List.map_nil, bitEncode_cons,
    show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
    show bitEncode ([] : List (List (ℕ × ℕ))) = [] from rfl, List.append_nil]

private theorem polyEncodeSystem : IsPolyTime encodeSystem := by
  -- Count only the frames, not the binary values: the unary counter is input-bounded.
  have binary : IsPolyTime (fun y : List Bool => encodeNat y.length) := by
    refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := UnaryNat.Lab.emit .hv)
      (done := UnaryNat.Lab.done) (Equiv.refl Bool) _
      (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
    intro y
    let S : ∀ k, List (EmitSS.Γ k) := Function.update (fun _ => []) EmitSS.K.A
      (y.map fun _ => EmitSS.U)
    obtain ⟨v, U, run, out, _⟩ := UnaryNat.run_raw y.length [] false S
      (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    refine ⟨v, U, ?_, ?_⟩
    · simpa [UnaryNat.component, S] using run
    · simpa [UnaryNat.component, Equiv.refl_symm] using out
  have hm : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
  have hp : IsPolyTime positiveRow := polyBlocks _ _ _
  have hn : IsPolyTime negativeRow := polyBlocks _ _ _
  have hi := polyField false true
  have ht := (polyField true false).comp polyDelimit
  exact polyAppend (((hi.comp hm).comp binary).comp polyDelimit)
    (polyAppend ((polyAppend ((hi.comp hp).comp polyDelimit)
      ((hi.comp hn).comp polyDelimit)).comp polyDelimit)
      (polyAppend (ht.comp hp) (ht.comp hn)))

private theorem encodeSystem_correct (as : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS as t) = zeroOneILPDec (encodeSystem (encodeSS as t)) := by
  have hw : WellFormed (systemOf as t) := by simp [WellFormed, systemOf]
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true, encodeSystem_encodeSS]
  simp [zeroOneILPDec, hw, feasible_iff]

/-- **SAT reduces to 0-1 INTEGER PROGRAMMING FEASIBILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 0-1 INTEGER PROGRAMMING; R. M. Karp, "Reducibility among combinatorial
problems" (1972). -/
public theorem satDec_polyManyOneRed_zeroOneILP :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec zeroOneILPDec := by
  apply (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
  refine ⟨encodeSystem ∘ reduceSS, isPolyTime_reduceSS.comp polyEncodeSystem, fun x => ?_⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply]
  unfold reduceSS
  split
  · split <;> exact encodeSystem_correct _ _
  · exact encodeSystem_correct [] 1

end MetaMathlibExt.Complexity.NPComplete.ZeroOneILP
