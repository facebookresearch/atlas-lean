/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DuallyChordalRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH K-COLORABILITY on dually chordal graphs belongs to NP

This module proves `graphColoringDuallyChordal_mem_NP`, establishing that
`graphColoringDuallyChordalDec` belongs to `Cslib.Complexity.NP`. The verifier and proof are
derived here.

## References

- [Garey and Johnson, *Computers and Intractability* (problem GT4)][garey1979computers]
  (not read; unverified): cited for problem `[GT4]` GRAPH K-COLORABILITY.
- [A. Leitert, *3-Colourability of dually chordal graphs in linear time*][leitert2012colourability]
  (not read; unverified): cited for Theorem 1 (NP-completeness of 4-COLOURABILITY on dually
  chordal graphs).
- [A. Brandstädt, V. D. Chepoi and F. F. Dragan, *The algorithmic use of hypertree structure and
  maximum neighbourhood orderings*][brandstadt1998algorithmic] (not read; unverified): cited for
  the universal-vertex construction and linear-time recognition of dually chordal graphs.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_185` (dually
  chordal), problem Colourability, note `ref_1504` (not read; unverified): cited for
  NP-completeness of colourability on dually chordal graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability BinaryNatEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
  (GraphColoringInstance Graph GraphColoringFeasible)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (gcCheck isPolyTime_gcCheck ok witness_length_le)
open MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw
  (Row OrderingOK duallyChordal_of_orderingOK exists_orderingOK length_bitEncode_rows_le
    orderingRaw orderingRaw_iff polyOrderingRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- Certificate format: under the repository's canonical `MetaMathlibExt.BitstringEncoding`, an
-- instance `(n, es, K)` is paired with `(cs, rs)` where `cs : List (ℕ × ℕ)` gives endpoint color
-- pairs along `es` for `GraphColoring.Verification.gcCheck`, and `rs : List DuallyChordalRaw.Row`
-- gives a maximum neighbourhood ordering of the active edge endpoints for
-- `DuallyChordalRaw.orderingRaw`. Isolated vertices are handled implicitly.
private abbrev Bits := List Bool
private abbrev Cert := List (ℕ × ℕ) × List Row

private def verifyRaw (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let nB := firstFrame x
  let esB := firstFrame (afterFrame x)
  let kB := afterFrame (afterFrame x)
  let csB := firstFrame w
  let rsB := afterFrame w
  (bitDecode (α := GraphColoringInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    decide (decodeNat [] < decodeNat kB) &&
    !decide (decodeNat nB < decodeNat kB) &&
    gcCheck x csB &&
    orderingRaw nB esB rsB

private def verify (q : Bits × Bits) : Bool :=
  verifyRaw (delimit q.1 ++ q.2)

private theorem polyVerifyRaw : IsPolyTime verifyRaw := by
  have hx := polyFirstFrame
  have hw := polyAfterFrame
  have hn := hx.comp polyFirstFrame
  have hes := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hcs := hw.comp polyFirstFrame
  have hrs := hw.comp polyAfterFrame
  have hPair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hPair) polyDecodable_nat)
  have hRow : PolyDecodable Row :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hPair)
  have hCert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list hPair) (polyDecodable_list hRow)
  have hgc : IsPolyTime fun s => gcCheck (firstFrame s) (firstFrame (afterFrame s)) :=
    (StreamScan.polyPair hx hcs).comp isPolyTime_gcCheck
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and (hInst _ hx) (hCert _ hw))
          (polyNatLt (polyConst []) hk))
        (polyNotB (polyNatLt hn hk)))
      hgc)
    (polyOrderingRaw hn hes hrs)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hunpack : IsPolyTime fun s =>
      delimit (unframeBits (firstFrame s)) ++ unframeBits (afterFrame s) :=
    polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  exact polyFromRaw (hunpack.comp polyVerifyRaw) fun ⟨x, w⟩ => by
    change verifyRaw
      (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
        unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) =
      verify (x, w)
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
    rfl

private theorem verify_decoded_iff {x w : Bits} {n K : ℕ} {es cs : List (ℕ × ℕ)}
    {rs : List Row}
    (hx : bitDecode (α := GraphColoringInstance) x = some (n, es, K))
    (hw : bitDecode (α := Cert) w = some (cs, rs)) :
    verify (x, w) = true ↔
      0 < K ∧ K ≤ n ∧ ok n K es cs = true ∧ OrderingOK n es rs := by
  have h1 : firstFrame (delimit x ++ w) = x := firstFrame_delimit x w
  have h2 : afterFrame (delimit x ++ w) = w := afterFrame_delimit x w
  obtain ⟨hnB, hesK⟩ := decode_pair_fields hx
  obtain ⟨hesB, hkB⟩ := decode_pair_fields hesK
  obtain ⟨hcsB, hrsB⟩ := decode_pair_fields hw
  have hnil : decodeNat [] = 0 := rfl
  unfold verify verifyRaw
  simp only [h1, h2, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    hnil, Option.some.inj hnB, Option.some.inj hkB, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt, gcCheck, hcsB, orderingRaw_iff hesB hrsB]
  tauto

private theorem sound {x w : Bits} (hv : verify (x, w) = true) :
    graphColoringDuallyChordalDec x = true := by
  have hdec : (bitDecode (α := GraphColoringInstance) x).isSome = true ∧
      (bitDecode (α := Cert) w).isSome = true := by
    have h' := hv
    simp only [verify, verifyRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true] at h'
    exact h'.1.1.1.1
  obtain ⟨⟨n, es, K⟩, hx⟩ := Option.isSome_iff_exists.mp hdec.1
  obtain ⟨⟨cs, rs⟩, hw⟩ := Option.isSome_iff_exists.mp hdec.2
  obtain ⟨hKpos, hKn, hok, hord⟩ := (verify_decoded_iff hx hw).mp hv
  obtain ⟨hwf_gc, hfeas⟩ := GraphColoring.Verification.sound hok
  have hdc := duallyChordal_of_orderingOK hwf_gc hord
  simp only [graphColoringDuallyChordalDec, hx, decide_eq_true_eq]
  exact ⟨⟨hwf_gc, ⟨hKpos, hKn⟩, hdc⟩, hfeas⟩

private theorem complete {x : Bits} (h : graphColoringDuallyChordalDec x = true) :
    ∃ w : Bits, w.length ≤ 100 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  dsimp only [graphColoringDuallyChordalDec] at h
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [hx] at h
  | some inst =>
    rcases inst with ⟨n, es, K⟩
    simp only [hx, decide_eq_true_eq] at h
    obtain ⟨⟨hwf_gc, ⟨hKpos, hKn⟩, hdc⟩, hfeas⟩ := h
    obtain ⟨cs, hok, hcsLen, hcsBd⟩ := GraphColoring.Verification.complete hwf_gc hfeas
    obtain ⟨rs, hord, hrsLen, hrsBd⟩ := exists_orderingOK hwf_gc hdc
    let L := x.length
    obtain ⟨pN, _, hx_eq, hpN, _⟩ :=
      Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have hnsize : n.size ≤ L + 1 := by
      have h1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le pN
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hpN,
        BinaryNatEncoding.length_encodeNat] at h1
      have h2 : pN.length ≤ L := by
        have := congrArg List.length hx_eq
        simp only [List.length_append, length_delimit] at this
        omega
      omega
    have hesLen : es.length ≤ L :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    refine ⟨bitEncode (cs, rs), ?_, (verify_decoded_iff hx (bitDecode_bitEncode (cs, rs))).mpr
      ⟨hKpos, hKn, hok, hord⟩⟩
    have hcsBits : (bitEncode cs).length ≤ L * (12 * L + 3) := by
      have h1 := witness_length_le cs (2 * es.length) hcsBd
      rw [hcsLen] at h1
      nlinarith only [h1, hesLen]
    have hrsBits : (bitEncode rs).length ≤ (2 * L) * (14 * (L + 1) + 7) := by
      have h1 := length_bitEncode_rows_le hrsBd
      dsimp only at hrsLen h1
      have h2 : rs.length ≤ 2 * L := by omega
      have h3 : 14 * n.size + 7 ≤ 14 * (L + 1) + 7 := by omega
      exact h1.trans (Nat.mul_le_mul h2 h3)
    have htot : (bitEncode (cs, rs)).length =
        2 * (bitEncode cs).length + (bitEncode rs).length + 1 := by
      change (delimit (bitEncode cs) ++ bitEncode rs).length = _
      simp only [List.length_append, length_delimit]
      omega
    rw [htot]
    nlinarith only [hcsBits, hrsBits]

/-- **GRAPH K-COLORABILITY on dually chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringDuallyChordal_mem_NP :
    graphColoringDuallyChordalDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + Polynomial.C 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  exact ⟨fun h => complete h, fun ⟨_, _, hv⟩ => sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
