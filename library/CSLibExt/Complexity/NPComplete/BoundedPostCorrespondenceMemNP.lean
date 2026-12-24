/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# Bounded Post correspondence belongs to NP

We prove NP membership using the selected sequence of dominoes as the certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Decidability.Post (Domino IsSolution top bottom)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ClosureCertificatesRaw (fdBelowRaw fdBelowRaw_eq polyFdBelowRaw)
open MinimumEquivalentDigraph (list_frames length_encode_list_le)

-- Compare decoded letters, since distinct payloads can denote the same natural number.
private def sameWord (x y : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] x y

private theorem sameWord_eq {x y : Bits} {u v : List ℕ}
    (hx : bitDecode x = some u) (hy : bitDecode y = some v) :
    sameWord x y = decide (u = v) := by
  rw [sameWord, all2_decode hx hy (Q := fun a b => decide (a = b))]
  · apply Bool.eq_iff_iff.mpr
    have h := List.forall₂_iff_zip (R := Eq) (l₁ := u) (l₂ := v)
    rw [List.forall₂_eq_eq_eq] at h
    simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall] using h.symm
  · intro a b i j ha hb
    rw [show decodeNat a = i from Option.some.inj ha, show decodeNat b = j from Option.some.inj hb]

private theorem polySameWord {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun t => sameWord (x t) (y t) :=
  polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) hx hy

private def sameDomino (x y : Bits) : Bool :=
  sameWord (firstFrame x) (firstFrame y) && sameWord (afterFrame x) (afterFrame y)

private def listed (tiles x : Bits) : Bool := anyF sameDomino x tiles

private theorem listed_eq {tiles x : Bits} {D : List (Domino ℕ)} {d : Domino ℕ}
    (hD : bitDecode tiles = some D) (hd : bitDecode x = some d) :
    listed tiles x = decide (d ∈ D) := by
  rw [listed, anyF_decode hD (Q := fun e => decide (d = e))]
  · apply Bool.eq_iff_iff.mpr
    simp
  · intro y e he
    obtain ⟨ht, hb⟩ := decode_pair_fields hd
    obtain ⟨ht', hb'⟩ := decode_pair_fields he
    rw [sameDomino, sameWord_eq ht ht', sameWord_eq hb hb']
    simp [Prod.ext_iff]

private theorem polyListed : IsPolyTime fun t => listed (firstFrame t) (afterFrame t) :=
  polyAnyF (P := sameDomino) (combine Bool.and
    (polySameWord (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polySameWord (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    polyAfterFrame polyFirstFrame

-- Select one field inside each domino frame, then remove just the outer frame boundaries.
private def readSide (upper : Bool) (w : Bits) : Bits :=
  unframeBits (frameMap (cutStep upper (!upper)) (fun _ => []) (some false) w)

private theorem polyReadSide (upper : Bool) : IsPolyTime (readSide upper) :=
  (polyFrameMap (cutStep upper (!upper)) (fun _ => []) (some false)).comp
    (show IsPolyTime unframeBits from polyBlocks _ _ _)

private theorem readSide_decode (upper : Bool) {w : Bits} {s : List (Domino ℕ)}
    (hw : bitDecode w = some s) :
    bitDecode (readSide upper w) = some (s.flatMap fun d => if upper then d.1 else d.2) := by
  obtain ⟨ps, rfl, hp⟩ := list_frames hw
  rw [readSide, frameMap_frames]
  clear hw
  induction hp with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, unframeBits, blocks_nil, List.flatMap_nil]
    exact bitDecode_bitEncode ([] : List ℕ)
  | @cons p d ps ds hd _ ih =>
    have hside : bitDecode (scan (cutStep upper (!upper)) (fun _ => []) (some false) p) =
        some (if upper then d.1 else d.2) := by
      cases upper
      · simpa [afterFrame_eq] using (decode_pair_fields hd).2
      · simpa [firstFrame_eq] using (decode_pair_fields hd).1
    unfold unframeBits at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, List.flatMap_singleton',
      List.nil_append, List.append_nil, List.flatMap_cons]
    rw [decode_list_nat] at hside ih ⊢
    obtain ⟨us, hu, eu⟩ := Option.map_eq_some_iff.mp hside
    obtain ⟨vs, hv, ev⟩ := Option.map_eq_some_iff.mp ih
    rw [blocks_decode_sound hu, blocks_decode_sound hv, ← List.flatten_append, ← List.map_append,
      undelimitBlocks_flatten_delimit, Option.map_some, List.map_append, eu, ev]

-- `fdBelowRaw` checks the alphabet bound on both words of a domino. `frameLt j xs`
-- compares the value of the binary number `j` with the number of frames in `xs`.
private def check (n tiles k w : Bits) : Bool :=
  (allF fdBelowRaw n tiles && (decide (0 < decodeNat k) &&
    (frameLt k tiles || frameCountEq k tiles))) &&
  ((frameLt [] w && (allF listed tiles w && sameWord (readSide true w) (readSide false w))) &&
    !frameLt k w)

private theorem check_iff {n tiles k w : Bits} {D s : List (Domino ℕ)}
    (hD : bitDecode tiles = some D) (hs : bitDecode w = some s) :
    check n tiles k w = true ↔ WellFormed (decodeNat n, D, decodeNat k) ∧
      IsSolution D s ∧ s.length ≤ decodeNat k := by
  have ht : bitDecode (readSide true w) = some (top s) := readSide_decode true hs
  have hb : bitDecode (readSide false w) = some (bottom s) := readSide_decode false hs
  have hk : (decodeNat k < D.length ∨ D.length = decodeNat k) ↔ decodeNat k ≤ D.length := by
    omega
  rw [check, allF_decode hD (Q := fun d => d.1.all (fun a => decide (a < decodeNat n)) &&
      d.2.all (fun a => decide (a < decodeNat n))) (fun _ _ => fdBelowRaw_eq n),
    allF_decode hs (Q := fun d => decide (d ∈ D)) (fun _ _ => listed_eq hD), sameWord_eq ht hb,
    frameLt_decode hD, frameCountEq_decode hD, frameLt_decode hs, frameLt_decode hs]
  simp only [WellFormed, IsSolution, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hk,
    show decodeNat [] = 0 from rfl, List.length_pos_iff]

private theorem polyCheck {n tiles k w : Bits → Bits} (hn : IsPolyTime n)
    (hD : IsPolyTime tiles) (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime fun t => check (n t) (tiles t) (k t) (w t) := by
  have halphabet := polyAllF (P := fdBelowRaw) (polyFdBelowRaw polyFirstFrame polyAfterFrame) hn hD
  have hbound := combine Bool.and (polyNatLt (polyConst []) hk)
    (combine Bool.or (polyFrameLt hk hD) (polyFrameCountEq hk hD))
  have hlisted := polyAllF (P := listed) polyListed hD hw
  have hmatch := polySameWord (hw.comp (polyReadSide true)) (hw.comp (polyReadSide false))
  have hsol := combine Bool.and (polyFrameLt (polyConst []) hw) (combine Bool.and hlisted hmatch)
  exact combine Bool.and (combine Bool.and halphabet hbound)
    (combine Bool.and hsol (polyNotB (polyFrameLt hk hw)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BoundedPostCorrespondenceInstance) q.1).isSome &&
    (bitDecode (α := List (Domino ℕ)) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

/-- The verifier runs in polynomial time. Unpacking the raw input and witness follows
`CSLibExt.Complexity.NPComplete.GraphMinorTestingMemNP`. -/
private theorem polyVerify : IsPolyTime verify := by
  have hl := polyDecodable_list polyDecodable_nat
  have hw := polyDecodable_list (polyDecodable_prod hl hl)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hw polyDecodable_nat)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have hr := hx.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hw _ hy))
    (polyCheck (hx.comp polyFirstFrame) (hr.comp polyFirstFrame) (hr.comp polyAfterFrame) hy)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_iff {x w : Bits} {i : BoundedPostCorrespondenceInstance}
    {s : List (Domino ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some s) :
    verify (x, w) = true ↔ WellFormed i ∧ IsSolution i.2.1 s ∧ s.length ≤ i.2.2 := by
  obtain ⟨n, D, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hD, hk⟩ := decode_pair_fields hr
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check_iff hD hw,
    show decodeNat (firstFrame x) = n from Option.some.inj hn,
    show decodeNat (afterFrame (afterFrame x)) = k from Option.some.inj hk]

private theorem certificate_length {x : Bits} {i : BoundedPostCorrespondenceInstance}
    {s : List (Domino ℕ)} (hx : bitDecode x = some i) (hi : WellFormed i)
    (hs : IsSolution i.2.1 s) (hk : s.length ≤ i.2.2) :
    (bitEncode s).length ≤ 6 * (x.length + 1) ^ 2 := by
  have hD := (decode_pair_fields (decode_pair_fields hx).2).1
  -- Charge one bit of input for every three bits of canonical domino encoding.
  let cost (d : Domino ℕ) := ((bitEncode d).length + 2) / 3
  have hcost (p : Bits) (d : Domino ℕ) (hd : bitDecode p = some d) : cost d ≤ p.length := by
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hd
    have := decoded_list_nat_encode_length_le hu
    have := decoded_list_nat_encode_length_le hv
    change ((delimit (bitEncode d.1) ++ bitEncode d.2).length + 2) / 3 ≤ _
    simp only [List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode cost hcost hD
  have htile (d : Domino ℕ) (hd : d ∈ s) : (bitEncode d).length ≤ 3 * x.length := by
    have h := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) (hs.2.1 d hd))).trans hsum
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    unfold cost at h
    omega
  have hlen := hk.trans (hi.2.2.trans (decoded_middle_list_length_le hx))
  calc
    _ ≤ s.length * (2 * (3 * x.length) + 1) := length_encode_list_le s _ htile
    _ ≤ x.length * (2 * (3 * x.length) + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ _ := by nlinarith

/-- **BOUNDED POST CORRESPONDENCE PROBLEM belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem boundedPostCorrespondence_mem_NP :
    boundedPostCorrespondenceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoundedPostCorrespondenceInstance) x with
  | none => simp [boundedPostCorrespondenceDec, verify, hx]
  | some i =>
    simp only [boundedPostCorrespondenceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, s, hs, hk⟩
      exact ⟨bitEncode s, by simpa using certificate_length hx hi hs hk,
        (verify_iff hx (bitDecode_bitEncode s)).mpr ⟨hi, hs, hk⟩⟩
    · rintro ⟨w, -, hv⟩
      have hw := hv
      simp only [verify, Bool.and_eq_true] at hw
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hw.1.2
      obtain ⟨hi, hsol, hk⟩ := (verify_iff hx hs).mp hv
      exact ⟨hi, s, hsol, hk⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
