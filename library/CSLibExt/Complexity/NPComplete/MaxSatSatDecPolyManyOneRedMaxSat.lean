/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxSatDefs
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to MAXIMUM SATISFIABILITY

This module proves `MetaMathlibExt.Complexity.NPComplete.MaxSat.satDec_polyManyOneRed_maxSat`.
It composes the reduction to MONOTONE 3-SAT with a framed transformation that sets the
threshold to the number of clauses. Syntax checks reject malformed inputs before transformation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev MonoInstance := MonotoneThreeSat.MonotoneThreeSatInstance

private def boundCheck (n p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat n)

private def polarityCheck (b : Bool) (_ p : List Bool) : Bool :=
  (afterFrame p).headD false == b

private def clauseCheck (n p : List Bool) : Bool :=
  frameCountEq (encodeNat 3) p && allF boundCheck n p &&
    (allF (polarityCheck true) [] p || allF (polarityCheck false) [] p)

private def syntaxCheck (x : List Bool) : Bool :=
  (bitDecode (α := MonoInstance) x).isSome &&
    allF clauseCheck (firstFrame x) (afterFrame x)

private def countBits (x : List Bool) : List Bool :=
  encodeNat (marks [false] x).length

private def toMaxSat (x : List Bool) : List Bool :=
  if syntaxCheck x then
    delimit (firstFrame x) ++ delimit (afterFrame x) ++ countBits (afterFrame x)
  else []

private theorem poly_boundCheck :
    IsPolyTime (fun s => boundCheck (firstFrame s) (afterFrame s)) :=
  polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame

private theorem poly_polarityCheck (b : Bool) :
    IsPolyTime (fun s => polarityCheck b (firstFrame s) (afterFrame s)) := by
  cases b
  · simpa [polarityCheck] using
      polyNotB (polyHead (polyAfterFrame.comp polyAfterFrame))
  · simpa [polarityCheck] using
      polyHead (polyAfterFrame.comp polyAfterFrame)

private theorem poly_clauseCheck :
    IsPolyTime (fun s => clauseCheck (firstFrame s) (afterFrame s)) := by
  exact combine Bool.and
    (combine Bool.and (polyFrameCountEq (polyConst (encodeNat 3)) polyAfterFrame)
      (polyAllF poly_boundCheck polyFirstFrame polyAfterFrame))
    (combine Bool.or
      (polyAllF (poly_polarityCheck true) (polyConst []) polyAfterFrame)
      (polyAllF (poly_polarityCheck false) (polyConst []) polyAfterFrame))

private theorem poly_syntaxCheck : IsPolyTime syntaxCheck := by
  have hd : PolyDecodable MonoInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  exact combine Bool.and (hd _ hi)
    (polyAllF poly_clauseCheck polyFirstFrame polyAfterFrame)

private theorem poly_countBits : IsPolyTime countBits := by
  have hm : IsPolyTime (marks [false]) := polyBlocks [] (fun _ => []) (fun _ => [false])
  have h := (hm.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have hf (p : List Bool) : firstFrame (delimit p) = p := by
    simpa using firstFrame_delimit p []
  change IsPolyTime (fun x => countBits x)
  simpa only [countBits, Function.comp_def, hf] using h

private theorem poly_toMaxSat : IsPolyTime toMaxSat :=
  polyIte poly_syntaxCheck
    (by simpa [List.append_assoc] using
      polyPack polyFirstFrame (polyPack polyAfterFrame (polyAfterFrame.comp poly_countBits)))
    (polyConst [])

private theorem boundCheck_decode {n p : List Bool} {N : ℕ} {l : ℕ × Bool}
    (hn : bitDecode n = some N) (hp : bitDecode p = some l) :
    boundCheck n p = decide (l.1 < N) := by
  obtain ⟨hl, _⟩ := decode_pair_fields hp
  change some (decodeNat n) = some N at hn
  change some (decodeNat (firstFrame p)) = some l.1 at hl
  simp only [Option.some.injEq] at hn hl
  simp [boundCheck, hn, hl]

private theorem polarityCheck_decode (b : Bool) {p : List Bool} {l : ℕ × Bool}
    (hp : bitDecode p = some l) : polarityCheck b [] p = (l.2 == b) := by
  obtain ⟨_, hb⟩ := decode_pair_fields hp
  simp [polarityCheck, bool_eq_of_decode hb]

private theorem clauseCheck_decode {n p : List Bool} {N : ℕ} {c : CNFClause}
    (hn : bitDecode n = some N) (hp : bitDecode p = some c) :
    clauseCheck n p = decide (c.length = 3 ∧ (∀ l ∈ c, l.1 < N) ∧
      ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false))) := by
  unfold clauseCheck
  rw [frameCountEq_decode hp, decode_encodeNat]
  rw [allF_decode hp (fun _ _ h => boundCheck_decode hn h)]
  rw [allF_decode hp (fun _ _ h => polarityCheck_decode true h)]
  rw [allF_decode hp (fun _ _ h => polarityCheck_decode false h)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq, and_assoc]

private theorem syntaxCheck_decode {x : List Bool} {i : MonoInstance}
    (hx : bitDecode x = some i) : syntaxCheck x = true ↔ MonotoneThreeSat.WellFormed i := by
  obtain ⟨hn, hφ⟩ := decode_pair_fields hx
  unfold syntaxCheck
  rw [hx]
  simp only [Option.isSome_some, Bool.true_and]
  rw [allF_decode hφ (fun _ _ h => clauseCheck_decode hn h)]
  simp only [List.all_eq_true, decide_eq_true_eq, MonotoneThreeSat.WellFormed]

private theorem countBits_decode {x : List Bool} {φ : CNF}
    (hx : bitDecode x = some φ) : bitDecode (countBits x) = some φ.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some φ at hx
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hx
  have he := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hp
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  change some (decodeNat (encodeNat (marks [false] x).length)) = some φ.length
  rw [decode_encodeNat, he, marks_frames]
  simp [← hl]

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a)
    (hr : bitDecode r = some b) : bitDecode (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hp, hr]

private theorem feasible_iff (n : ℕ) (φ : CNF) :
    MaxSatFeasible (n, φ, φ.length) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) := by
  constructor
  · rintro ⟨a, ha, sub, hs, hk, hsat⟩
    have he : sub = φ := hs.eq_of_length_le hk
    subst sub
    exact ⟨a, ha, hsat⟩
  · rintro ⟨a, ha, hsat⟩
    exact ⟨a, ha, φ, List.Sublist.refl _, le_rfl, hsat⟩

private theorem toMaxSat_correct (x : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec x = maxSatDec (toMaxSat x) := by
  classical
  cases hx : bitDecode (α := MonoInstance) x with
  | none =>
    simp only [toMaxSat, syntaxCheck, hx, Option.isSome_none, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    simp only [MonotoneThreeSat.monotoneThreeSatDec, hx]
    rfl
  | some i =>
    obtain ⟨n, φ⟩ := i
    have hc := syntaxCheck_decode hx
    by_cases hw : MonotoneThreeSat.WellFormed (n, φ)
    · have hm : WellFormed (n, φ, φ.length) := fun c h l hl => (hw c h).2.1 l hl
      obtain ⟨hn, hφ⟩ := decode_pair_fields hx
      have hd := decode_pack hn (decode_pack hφ (countBits_decode hφ))
      have hs : syntaxCheck x = true := hc.mpr hw
      simp only [toMaxSat, hs, ↓reduceIte]
      rw [List.append_assoc]
      simp only [MonotoneThreeSat.monotoneThreeSatDec, hx, maxSatDec, hd, hm,
        hw, true_and, feasible_iff]
    · have hs : syntaxCheck x = false := Bool.eq_false_iff.mpr fun h => hw (hc.mp h)
      simp only [toMaxSat, hs, Bool.false_eq_true, ↓reduceIte]
      simp only [MonotoneThreeSat.monotoneThreeSatDec, hx, hw, false_and, decide_false]
      rfl

end Helpers

/-- **SAT reduces to MAXIMUM SATISFIABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM SATISFIABILITY. -/
public theorem satDec_polyManyOneRed_maxSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxSatDec
    := by
  exact (MonotoneThreeSat.monotoneThreeSat_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨toMaxSat, poly_toMaxSat, toMaxSat_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MaxSat
