/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoalitionalManipulationBordaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Tactic.IntervalCases

/-!
# NP membership of weighted coalitional manipulation for three-candidate Borda

The witness supplies weighted ballots. The verifier checks their rankings with the same
validity test as for the original electorate, and compares their weights in order with those
in the instance. It tabulates one binary contribution per ballot, then reads the sum from
the target field of the PARTITION reduction. No loop is bounded by a voter's weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Computing scores from raw ballot frames -/

private def contribution (c v : List Bool) : List Bool :=
  let r := firstFrame v
  let pts := if decide (decodeNat (firstFrame r) = decodeNat c) then encodeNat 2
    else if decide (decodeNat (firstFrame (afterFrame r)) = decodeNat c) then encodeNat 1
    else encodeNat 0
  encodeNat (decodeNat (afterFrame v) * decodeNat pts)

private theorem polyContribution {c v : List Bool → List Bool} (hc : IsPolyTime c)
    (hv : IsPolyTime v) : IsPolyTime fun s => contribution (c s) (v s) := by
  have hr := hv.comp polyFirstFrame
  exact polyEncodeMul (hv.comp polyAfterFrame)
    (polyIte (polyNatEq (hr.comp polyFirstFrame) hc) (polyConst (encodeNat 2))
      (polyIte (polyNatEq ((hr.comp polyAfterFrame).comp polyFirstFrame) hc)
        (polyConst (encodeNat 1)) (polyConst (encodeNat 0))))

private theorem contribution_eq (c : List Bool) {v : List Bool} {b : List ℕ × ℕ}
    (hv : bitDecode v = some b) (hr : IsRanking b.1) :
    contribution c v = encodeNat (b.2 * points bordaVector b.1 (decodeNat c)) := by
  obtain ⟨r, w⟩ := b
  obtain ⟨s, t, rfl, hs, ht⟩ := decoded_pair_parts hv
  have hl : r.length = 3 := List.Perm.length_eq hr
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, r = [a, b, d] := by
    match r, hl with
    | [a, b, d], _ => exact ⟨a, b, d, rfl⟩
  have hw : decodeNat t = w := Option.some.inj ht
  rw [decode_list_nat] at hs
  obtain ⟨bs, hbs, he⟩ := Option.map_eq_some_iff.mp hs
  match bs, he with
  | [x, y, z], he =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl, -⟩ := he
    rw [blocks_decode_sound hbs]
    simp only [contribution, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      firstFrame_delimit, afterFrame_delimit, hw, points, bordaVector, List.idxOf_cons,
      beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> simp_all [List.getD, eq_comm]

private def column (c vs : List Bool) : List Bool :=
  (List.range (marks [false] vs).length).flatMap fun j =>
    delimit (contribution c (frameAt (encodeNat j) vs))

private theorem polyColumn {c vs : List Bool → List Bool} (hc : IsPolyTime c)
    (hv : IsPolyTime vs) : IsPolyTime fun s => column (c s) (vs s) := by
  have hm : IsPolyTime (marks [false]) := polyBlocks ..
  have hn := (hv.comp hm).comp (polySize Polynomial.X)
  simp only [Function.comp_def, Polynomial.eval_X] at hn
  have hj : IsPolyTime (fun s => encodeNat (firstFrame s).length) := by
    have h := (polyAppend (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
      (polyConst [])).comp polyFirstFrame
    simpa only [Function.comp_def, firstFrame_delimit] using h
  exact polyFlatMapRange (f := fun s j => delimit (contribution (c s)
    (frameAt (encodeNat j) (vs s)))) hn ((polyContribution (polyAfterFrame.comp hc)
      (polyFrameAt hj (polyAfterFrame.comp hv))).comp polyDelimit)

private theorem column_eq (c : List Bool) {vs : List Bool} {V : List (List ℕ × ℕ)}
    (hv : bitDecode vs = some V) (hr : ∀ v ∈ V, IsRanking v.1) :
    column c vs = bitEncode (V.map fun v => v.2 * points bordaVector v.1 (decodeNat c)) := by
  have hlen : (marks [false] vs).length = V.length := by
    change (undelimitBlocks vs).bind (List.mapM bitDecode) = some V at hv
    obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hv
    rw [blocks_decode_sound hb, marks_frames, length_eq_of_mapM_eq_some bitDecode hd]
    simp
  unfold column
  rw [hlen, List.flatMap_def]
  change _ = (((V.map _).map bitEncode).map delimit).flatten
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  have h := frameAt_decode hv (j := encodeNat i) (by simpa using hi)
  simp only [decode_encodeNat] at h
  simp only [List.getElem_map, List.getElem_range, BinaryNatEncoding.bitEncode_nat]
  rw [contribution_eq c h (hr _ (List.getElem_mem ..))]

private def tally (c vs : List Bool) : List Bool :=
  firstFrame (Partition.reduceToSubsetSum (column c vs))

private theorem polyTally {c vs : List Bool → List Bool} (hc : IsPolyTime c)
    (hv : IsPolyTime vs) : IsPolyTime fun s => tally (c s) (vs s) :=
  ((polyColumn hc hv).comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame

private theorem tally_eq (c : List Bool) {vs : List Bool} {V : List (List ℕ × ℕ)}
    (hv : bitDecode vs = some V) (hr : ∀ v ∈ V, IsRanking v.1) :
    decodeNat (tally c vs) = score bordaVector V (decodeNat c) := by
  simp [tally, column_eq c hv hr, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS,
    score]

/-! ### Matching the weights and checking the three comparisons -/

private def sameWeight (_ v w : List Bool) : Bool :=
  decide (decodeNat (afterFrame v) = decodeNat w)

private theorem weights_iff {vs ws : List Bool} {V : List (List ℕ × ℕ)} {W : List ℕ}
    (hv : bitDecode vs = some V) (hw : bitDecode ws = some W) :
    all2 sameWeight [] vs ws = true ↔ V.map Prod.snd = W := by
  rw [all2_decode (Q := fun v w => decide (v.2 = w)) hv hw]
  · clear hv hw
    induction V generalizing W with
    | nil => cases W <;> simp
    | cons v V ih =>
      cases W with
      | nil => simp
      | cons w W =>
        simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
          List.map_cons, List.cons.injEq, ← ih, Bool.and_eq_true, decide_eq_true_eq]
        tauto
  · intro v w b n hb hn
    have h : decodeNat (afterFrame v) = b.2 := Option.some.inj (decode_pair_fields hb).2
    simp only [sameWeight, h, show decodeNat w = n from Option.some.inj hn]

private def total (c s w : List Bool) : List Bool :=
  encodeNat (decodeNat (tally c s) + decodeNat (tally c w))

private theorem polyTotal {c s w : List Bool → List Bool} (hc : IsPolyTime c)
    (hs : IsPolyTime s) (hw : IsPolyTime w) : IsPolyTime fun t => total (c t) (s t) (w t) :=
  polyEncodeAdd (polyTally hc hs) (polyTally hc hw)

private def beats (p s w : List Bool) (c : ℕ) : Bool :=
  decide (c = decodeNat p) ||
    decide (decodeNat (total (encodeNat c) s w) < decodeNat (total p s w))

private theorem polyBeats {p s w : List Bool → List Bool} (hp : IsPolyTime p)
    (hs : IsPolyTime s) (hw : IsPolyTime w) (c : ℕ) :
    IsPolyTime fun t => beats (p t) (s t) (w t) c := by
  have hc := polyConst (encodeNat c)
  have he := polyNatEq hc hp
  simp only [decode_encodeNat] at he
  exact combine Bool.or he (polyNatLt (polyTotal hc hs hw) (polyTotal hp hs hw))

private theorem beats_iff (p : List Bool) {s w : List Bool} {S V : List (List ℕ × ℕ)}
    (hs : bitDecode s = some S) (hw : bitDecode w = some V)
    (hS : ∀ v ∈ S, IsRanking v.1) (hV : ∀ v ∈ V, IsRanking v.1) :
    (beats p s w 0 && beats p s w 1 && beats p s w 2) = true ↔
      ∀ c < 3, c ≠ decodeNat p →
        score bordaVector (S ++ V) c < score bordaVector (S ++ V) (decodeNat p) := by
  have one (c : ℕ) : beats p s w c = true ↔ (c ≠ decodeNat p →
      score bordaVector (S ++ V) c < score bordaVector (S ++ V) (decodeNat p)) := by
    simp only [beats, total, decode_encodeNat, tally_eq _ hs hS, tally_eq _ hw hV,
      Bool.or_eq_true, decide_eq_true_eq, score, List.map_append, List.sum_append,
      ne_eq, imp_iff_not_or, not_not]
  simp only [Bool.and_eq_true, one]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩ c hc
    interval_cases c <;> assumption
  · exact fun h => ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩

-- Treat the certificate as an electorate with no further manipulators and candidate zero.
private def asInstance (w : List Bool) := delimit w ++ bitEncode (([], 0) : List ℕ × ℕ)

private theorem validBallots_iff (w : List Bool) :
    instanceValid (asInstance w) = true ↔
      ∃ V : List (List ℕ × ℕ), bitDecode w = some V ∧ ∀ v ∈ V, IsRanking v.1 := by
  rw [instanceValid_eq_true_iff]
  have e : bitDecode (α := CoalitionalManipulationInstance) (asInstance w) =
      (bitDecode (α := List (List ℕ × ℕ)) w).map (fun V => (V, [], 0)) := by
    rw [bitDecode_prod_eq, asInstance, undelimit_delimit]
    simp [bitDecode_bitEncode]
    cases bitDecode (α := List (List ℕ × ℕ)) w <;> rfl
  simp only [e, Option.map_eq_some_iff, Prod.mk.injEq, IsRanking]
  constructor
  · rintro ⟨S, T, p, ⟨V, hv, rfl, -, -⟩, hS, -⟩
    exact ⟨V, hv, hS⟩
  · rintro ⟨V, hv, hV⟩
    exact ⟨V, [], 0, ⟨V, hv, rfl, rfl, rfl⟩, hV, by decide⟩

private def verifyBorda (q : List Bool × List Bool) : Bool :=
  let s := firstFrame q.1
  let ws := firstFrame (afterFrame q.1)
  let p := afterFrame (afterFrame q.1)
  let test := beats p s q.2
  instanceValid q.1 && instanceValid (asInstance q.2) && all2 sameWeight [] q.2 ws &&
    (test 0 && test 1 && test 2)

private theorem polyVerifyBorda : IsPolyTime verifyBorda := by
  have hu : IsPolyTime unframeBits := polyBlocks ..
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hb := polyBeats ((hx.comp polyAfterFrame).comp polyAfterFrame) (hx.comp polyFirstFrame) hw
  have he : IsPolyTime fun t => sameWeight (firstFrame t) (firstFrame (afterFrame t))
      (afterFrame (afterFrame t)) :=
    polyNatEq ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame)
  have hv := combine Bool.and (hx.comp isPolyTime_instanceValid)
    ((polyPack hw (polyConst (bitEncode (([], 0) : List ℕ × ℕ)))).comp isPolyTime_instanceValid)
  have ha := polyAll2 (P := sameWeight) he (polyConst []) hw
    ((hx.comp polyAfterFrame).comp polyFirstFrame)
  apply polyFromRaw (combine Bool.and (combine Bool.and hv ha)
    (combine Bool.and (combine Bool.and (hb 0) (hb 1)) (hb 2)))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verifyBorda_iff (x w : List Bool) : verifyBorda (x, w) = true ↔
    ∃ (S : List (List ℕ × ℕ)) (W : List ℕ) (p : ℕ) (V : List (List ℕ × ℕ)),
      bitDecode x = some (S, W, p) ∧ WellFormed (S, W, p) ∧ bitDecode w = some V ∧
      (∀ v ∈ V, IsRanking v.1) ∧ V.map Prod.snd = W ∧
      ∀ c < 3, c ≠ p → score bordaVector (S ++ V) c < score bordaVector (S ++ V) p := by
  let test := beats (afterFrame (afterFrame x)) (firstFrame x) w
  have checks {S : List (List ℕ × ℕ)} {W : List ℕ} {p : ℕ} {V : List (List ℕ × ℕ)}
      (hx : bitDecode x = some (S, W, p)) (hs : WellFormed (S, W, p))
      (hw : bitDecode w = some V) (hv : ∀ v ∈ V, IsRanking v.1) :
      (all2 sameWeight [] w (firstFrame (afterFrame x)) = true ∧
        (test 0 && test 1 && test 2) = true) ↔ V.map Prod.snd = W ∧
        ∀ c < 3, c ≠ p → score bordaVector (S ++ V) c < score bordaVector (S ++ V) p := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
    obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
    have hp : decodeNat (afterFrame (afterFrame x)) = p := Option.some.inj h₄
    unfold test
    rw [weights_iff hw h₃, beats_iff _ h₁ hw hs.1 hv, hp]
  unfold verifyBorda
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, instanceValid_eq_true_iff,
    validBallots_iff, and_assoc]
  constructor
  · rintro ⟨⟨⟨S, W, p, hx, hs⟩, ⟨V, hw, hv⟩⟩, h⟩
    exact ⟨S, W, p, V, hx, hs, hw, hv, (checks hx hs hw hv).mp h⟩
  · rintro ⟨S, W, p, V, hx, hs, hw, hv, h⟩
    exact ⟨⟨⟨S, W, p, hx, hs⟩, V, hw, hv⟩, (checks hx hs hw hv).mpr h⟩

/-! ### A linear bound on encoded witnesses -/

-- A ranking takes at most 15 bits. Framing it inside a ballot adds at most 31 bits,
-- doubled once more by the outer list framing; the weight field was already framed in W.
private theorem witness_length (T : List (List ℕ)) (W : List ℕ)
    (hT : ∀ v ∈ T, IsRanking v) :
    (bitEncode (T.zip W)).length ≤ 62 * T.length + (bitEncode W).length := by
  induction T generalizing W with
  | nil => exact Nat.zero_le _
  | cons r T ih =>
    cases W with
    | nil => exact Nat.zero_le _
    | cons w W =>
      have hr : r.Perm [0, 1, 2] := hT r (by simp)
      have hl : (bitEncode r).length ≤ 15 := by
        have h := list_nat_encode_length_le r 2 fun a ha => by
          have := hr.mem_iff.mp ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl <;> decide
        rw [hr.length_eq] at h
        exact h
      have ht := ih W (fun v hv => hT v (List.mem_cons_of_mem _ hv))
      change (delimit (delimit (bitEncode r) ++ bitEncode w) ++ bitEncode (T.zip W)).length ≤
        62 * (r :: T).length + (delimit (bitEncode w) ++ bitEncode W).length
      simp only [List.length_append, length_delimit, List.length_cons]
      omega

/-- **CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem coalitionalManipulationBorda_mem_NP :
    coalitionalManipulationBordaDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 65 * Polynomial.X, verifyBorda, polyVerifyBorda, fun x => ?_⟩
  constructor
  · intro h
    unfold coalitionalManipulationBordaDec at h
    split at h
    · rename_i i hi
      obtain ⟨S, W, p⟩ := i
      rw [decide_eq_true_eq] at h
      obtain ⟨hs, T, hl, hr, hwin⟩ := h
      change T.length = W.length at hl
      refine ⟨bitEncode (T.zip W), ?_, (verifyBorda_iff _ _).mpr
        ⟨S, W, p, T.zip W, hi, hs, bitDecode_bitEncode _,
          fun v hv => hr _ (List.of_mem_zip hv).1, List.map_snd_zip hl.ge, hwin⟩⟩
      have hn := decoded_middle_list_length_le hi
      have hw := decoded_list_nat_encode_length_le
        (decode_pair_fields (decode_pair_fields hi).2).1
      have h₁ := length_afterFrame_le x
      have h₂ := length_frames (afterFrame x)
      have ht := witness_length T W hr
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · contradiction
  · rintro ⟨w, -, hw⟩
    obtain ⟨S, W, p, V, hx, hs, hv, hr, he, hwin⟩ := (verifyBorda_iff x w).mp hw
    have hf : CoalitionalManipulationBordaFeasible (S, W, p) := by
      refine ⟨V.map Prod.fst, ?_, ?_, ?_⟩
      · change (V.map Prod.fst).length = W.length
        rw [← he, List.length_map, List.length_map]
      · intro r h
        obtain ⟨v, hv', rfl⟩ := List.mem_map.mp h
        exact hr v hv'
      · dsimp only
        rw [← List.zip_of_prod rfl he]
        exact hwin
    simp [coalitionalManipulationBordaDec, hx, hs, hf]

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
