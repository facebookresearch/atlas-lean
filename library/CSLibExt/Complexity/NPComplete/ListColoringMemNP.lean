/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ListColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.GetD

/-!
# LIST COLORING belongs to NP

The certificate lists one color per vertex. Two existing polynomial-time verifiers do most
of the work:

* Give GRAPH COLORING the edge list itself as its certificate, coloring each endpoint by
  its vertex number. This checks the graph format without restricting the actual colors.
* Give BINARY CONSTRAINT SATISFACTION the color lists as domains and no constraints. This
  checks the entire assignment, including isolated vertices, and bounds the bit length of
  each chosen color even when the input uses a noncanonical encoding.

The remaining checks count the lists and compare the assigned colors at each edge. They
iterate over frames, not up to the value of a binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ListColoring

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp CspVerify
open GraphColoring.Verification

/-- Using the identity coloring turns the graph verifier into a well-formedness check. -/
private theorem identityCheck_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  simp only [ok, recs, List.zipWith_self, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em (n = 0)⟩, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} he hf hne => ?_
    apply (pairOk_iff ..).mpr
    refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    have heq : e = (f.2, f.1) := Prod.ext h.1 h.2
    exact (hw f hf).2.2.2 (heq ▸ he)

/-- The two indexed colors differ, comparing decoded numbers rather than their encodings. -/
private def distinctColors (w e : List Bool) : Bool :=
  !decide (decodeNat (frameAt (firstFrame e) w) = decodeNat (frameAt (afterFrame e) w))

private theorem checkEdges_iff {E w : List Bool} {es : List (ℕ × ℕ)} {a : List ℕ}
    (hE : bitDecode E = some es) (hw : bitDecode w = some a) :
    allF distinctColors w E = true ↔ ∀ e ∈ es, a.getD e.1 0 ≠ a.getD e.2 0 := by
  have lookup (j : List Bool) : decodeNat (frameAt j w) = a.getD (decodeNat j) 0 := by
    rw [decode_list_nat] at hw
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
    rw [frameAt, hb]
    exact (List.getD_map bs [] decodeNat).symm
  rw [allF_decode hE (Q := fun e => !decide (a.getD e.1 0 = a.getD e.2 0)) ?_]
  · simp [List.all_eq_true]
  · rintro b ⟨u, v⟩ hb
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    rw [distinctColors, lookup, lookup, (Option.some.inj hu : decodeNat (firstFrame b) = u),
      (Option.some.inj hv : decodeNat (afterFrame b) = v)]

/-- Regard the color lists as a CSP with no binary constraints. -/
private theorem decodeDomains {L : List Bool} {ls : List (List ℕ)} (hL : bitDecode L = some ls) :
    bitDecode (α := BinaryCsp.BinaryCspInstance) (delimit L) = some (ls, []) := by
  rw [ManipulationInstance.bitDecode_prod_eq, show undelimit (delimit L) = some (L, []) by
    simpa using undelimit_delimit L [], Option.bind_some, hL]
  rfl

private def verify (q : List Bool × List Bool) : Bool :=
  let N := firstFrame q.1
  let E := firstFrame (afterFrame q.1)
  let L := afterFrame (afterFrame q.1)
  (bitDecode (α := ListColoringInstance) q.1).isSome &&
    gcCheck (delimit N ++ (delimit E ++ N)) E && frameCountEq N L &&
    cspCheck (delimit L) q.2 && allF distinctColors q.2 E

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hl := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hi : PolyDecodable ListColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
  have hg := (polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  have hc := (polyPair (hl.comp polyDelimit) hw).comp isPolyTime_cspCheck
  have hd : IsPolyTime fun s => distinctColors (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq (polyFrameAt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyFrameAt (polyAfterFrame.comp polyAfterFrame) polyFirstFrame))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hi _ hx) hg) (polyFrameCountEq hn hl)) hc) (polyAllF hd hw he)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem verify_iff {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)} {ls : List (List ℕ)}
    (hx : bitDecode x = some (n, es, ls)) (w : List Bool) :
    verify (x, w) = true ↔ WellFormed (n, es, ls) ∧
      ∃ a : List ℕ, bitDecode w = some a ∧ a.length = n ∧
        (∀ v < n, a.getD v 0 ∈ ls.getD v []) ∧ ∀ e ∈ es, a.getD e.1 0 ≠ a.getD e.2 0 := by
  obtain ⟨hN, hrest⟩ := decode_pair_fields hx
  obtain ⟨hE, hL⟩ := decode_pair_fields hrest
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
      hN, hE, Option.map_some]
  simp only [verify, hx, Option.isSome_some, gcCheck, hg, hE, Bool.and_eq_true, true_and,
    identityCheck_iff, frameCountEq_decode hL, (Option.some.inj hN : decodeNat (firstFrame x) = n),
    decide_eq_true_eq, cspCheck_iff, decodeDomains hL, Option.some.injEq]
  constructor
  · rintro ⟨⟨⟨⟨hnd, he⟩, hl⟩, ⟨_, a, rfl, ha, -, hlen, hmem, -⟩⟩, hd⟩
    subst hl
    exact ⟨⟨hnd, he, rfl⟩, a, ha, hlen, hmem, (checkEdges_iff hE ha).mp hd⟩
  · rintro ⟨⟨hnd, he, hl⟩, a, ha, hlen, hmem, hd⟩
    change ls.length = n at hl
    subst hl
    exact ⟨⟨⟨⟨hnd, he⟩, rfl⟩, ⟨(ls, []), a, rfl, ha, by simp [BinaryCsp.WellFormed],
      hlen, hmem, by simp⟩⟩, (checkEdges_iff hE ha).mpr hd⟩

/-- Every chosen color occurs in the input. Bound its binary size, not its value. -/
private theorem certificate_bound {L : List Bool} {ls : List (List ℕ)} {a : List ℕ}
    (hL : bitDecode L = some ls) (hlen : a.length = ls.length)
    (hmem : ∀ v < ls.length, a.getD v 0 ∈ ls.getD v []) {m : ℕ} (hm : L.length ≤ m) :
    (bitEncode a).length ≤ m * (4 * m + 3) := by
  have hsize : ∀ c ∈ a, c.size ≤ 2 * m + 1 := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hc
    have hv' : v < ls.length := hlen ▸ hv
    have h := hmem v hv'
    rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hv'] at h
    have hb := size_le_of_mem_domain (decodeDomains hL) (List.getElem_mem hv') h
    rw [length_delimit] at hb
    omega
  refine (list_nat_encode_length_le a _ hsize).trans (Nat.mul_le_mul ?_ (by omega))
  rw [hlen]
  exact (decoded_list_length_le hL).trans hm

/-- **LIST COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem listColoring_mem_NP :
    listColoringDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 3), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := ListColoringInstance) x with
  | none => simp [listColoringDec, hx, verify]
  | some i =>
    obtain ⟨n, es, ls⟩ := i
    simp only [listColoringDec, hx, decide_eq_true_eq, verify_iff hx, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hw, a, hlen, hmem, hd⟩
      refine ⟨bitEncode a, ?_, hw, a, bitDecode_bitEncode a, hlen, hmem, hd⟩
      have hl : ls.length = n := hw.2.2
      subst hl
      exact certificate_bound (decode_pair_fields (decode_pair_fields hx).2).2 hlen hmem
        ((length_afterFrame_le _).trans (length_afterFrame_le x))
    · rintro ⟨w, -, hw, a, -, hlen, hmem, hd⟩
      exact ⟨hw, a, hlen, hmem, hd⟩

end MetaMathlibExt.Complexity.NPComplete.ListColoring
