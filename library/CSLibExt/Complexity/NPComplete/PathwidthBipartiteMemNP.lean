/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PathwidthBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# PATHWIDTH on bipartite graphs is in NP

The binary vertex count may be exponential in the input length. We certify the simple edge
list and a two-colouring with `GraphColoring.Verification`, and give a list of time-stamped
bags covering the edges, checked by `PathwidthBagCertificates.bagsOK` and, on raw strings, by
`PathwidthBagCertificates.readBags`. The verifier never enumerates vertices or loops up to the
value of a stamp or the width bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PathwidthChordalGraphs (Graph IsPathDecomposition PathwidthChordalGraphsInstance
  PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PathwidthBagCertificates

private abbrev Row := ℕ × List ℕ
private abbrev Certificate := List (ℕ × ℕ) × List Row

/-- Check a two-colouring of the edge list, positivity of the bound and the sparse bags. -/
private def check (i : PathwidthChordalGraphsInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 && decide (0 < i.2.2) && bagsOK i.2.1 i.2.2 c.2

private theorem check_sound {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨n, es, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, hc⟩ := GraphColoring.Verification.sound h.1.1
  exact ⟨⟨hw, hc, h.1.2⟩, feasible_of_bagsOK h.2⟩

private theorem check_complete {x : List Bool} {i : PathwidthChordalGraphsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨R, hR, hlen, hrow⟩ := exists_bagsOK_of_feasible (n := n) (K := K) (es := es)
    (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1, (hw.1.2 e he).2.2.1⟩) hf
  obtain ⟨cs, hcs, hc, hb⟩ := GraphColoring.Verification.complete
    (n := n) (K := 2) (es := es) hw.1 hw.2.1
  refine ⟨(cs, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hcs, hw.2.2⟩, hR⟩
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have hs := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at hs
    simp only [List.length_append, length_delimit]
    omega
  have hbits := MinimumEquivalentDigraph.length_encode_list_le R
    (2 * x.length + 1 + 2 * x.length * (2 * (x.length + 1) + 1)) fun b h => by
      obtain ⟨ht, hl, hv⟩ := hrow b h
      have hs : b.1.size ≤ x.length := Nat.size_le.mpr ((ht.trans_le he).trans Nat.lt_two_pow_self)
      have hu := list_nat_encode_length_le b.2 (x.length + 1) fun v hv' =>
        (Nat.size_le_size (hv v hv').le).trans hn
      change (delimit (bitEncode b.1) ++ bitEncode b.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (by omega) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
  have hcolors := GraphColoring.Verification.witness_length_le cs _ hb
  rw [hc] at hcolors
  have h₁ := hbits.trans (Nat.mul_le_mul_right _ (hlen.trans he))
  have h₂ := hcolors.trans (Nat.mul_le_mul he (show 6 * (2 * es.length) + 3 ≤
      6 * (2 * x.length) + 3 by omega))
  change (delimit (bitEncode cs) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### Reading the certificate on raw strings -/

private abbrev Bits := List Bool

private def readCheck (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ)))
      (firstFrame w) && decide (0 < decodeNat K) && readBags E K (afterFrame w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PathwidthChordalGraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && readCheck q.1 q.2

private theorem readCheck_eq {x w : Bits} {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : readCheck x w = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, rs⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hcs, hr⟩ := decode_pair_fields hw
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ bitEncode (2 : ℕ))) =
      some (n, es, 2) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]
  simp only [readCheck, check, GraphColoring.Verification.gcCheck, hg, hcs, Option.some.inj hk,
    readBags_eq he hk hr]

/-! ### Polynomial time on all inputs -/

private theorem polyReadCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => readCheck (X s) (W s) := by
  have hN := hx.comp polyFirstFrame
  have hE := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hx.comp polyAfterFrame).comp polyAfterFrame
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hgraph := polyPack hN (polyPack hE (const (bitEncode (2 : ℕ))))
  have hgc := (StreamScan.polyPair hgraph (hw.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and hgc (polyNatLt (const []) hK))
    (polyReadBags hE hK (hw.comp polyAfterFrame))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have hi : PolyDecodable PathwidthChordalGraphsInstance :=
    polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod pairs (polyDecodable_list (polyDecodable_prod nat (polyDecodable_list nat)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyReadCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **PATHWIDTH OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pathwidthBipartite_mem_NP :
    pathwidthBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none => simp [pathwidthBipartiteDec, hx, verify]
  | some i =>
    simp only [pathwidthBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      simp [verify, hx, readCheck_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (c := c)
        rwa [← readCheck_eq hx hw, ← show verify (x, w) = readCheck x w by simp [verify, hx, hw]]

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartite
