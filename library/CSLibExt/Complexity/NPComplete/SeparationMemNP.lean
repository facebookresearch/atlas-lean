/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SeparationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CyclicBandwidthMemNP
import CSLibExt.Complexity.NPComplete.GraphHomomorphismMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SEPARATION belongs to NP

The vertex count `n` and separation bound `K` are binary. The certificate gives just the two
positions for each listed edge, keeping the gaps occupied by isolated vertices without listing
those vertices. As in CYCLIC BANDWIDTH, the GRAPH COLORING check with `n` colours is run both
ways: vertices determine positions and positions determine vertices. This partial bijection
extends to a permutation. To test the strict separation bound we compare each position with
the other position plus `K` in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Separation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Bandwidth (BandwidthInstance)
open GraphColoring.Verification
open CyclicBandwidth (Pairs gcInput gcInput_eq ok_of_layout exists_layout_of_ok pairs_bound)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def gap (k p : List Bool) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  decide (a + decodeNat k < b) || decide (b + decodeNat k < a)

private def checkRaw (x w : List Bool) : Bool :=
  let n := firstFrame x
  let es := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  gcCheck (gcInput n es) w && gcCheck (gcInput n w) es &&
    decide (0 < decodeNat k) && allF gap k w

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BandwidthInstance) q.1).isSome && checkRaw q.1 q.2

private theorem verify_iff {x w : List Bool} {n K : ℕ} {es : Pairs}
    (hx : bitDecode x = some (n, es, K)) : verify (x, w) = true ↔
      ∃ ps : Pairs, bitDecode w = some ps ∧ ok n n es ps = true ∧ ok n n ps es = true ∧
        0 < K ∧ ∀ p ∈ ps, K < Nat.dist p.1 p.2 := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
  simp only [verify, hx, Option.isSome_some, Bool.true_and, checkRaw]
  cases hw : bitDecode (α := Pairs) w with
  | none =>
    have bad (y) : gcCheck y w = false := by
      unfold gcCheck
      rw [hw]
      cases bitDecode (α := GraphColoring.GraphColoringInstance) y <;> rfl
    simp [bad]
  | some ps =>
    have hall : allF gap (afterFrame (afterFrame x)) w =
        ps.all fun p => decide (K < Nat.dist p.1 p.2) := by
      apply allF_decode hw
      intro b p hb
      obtain ⟨ha, hb'⟩ := decode_pair_fields hb
      rw [gap, ek, (Option.some.inj ha : decodeNat (firstFrame b) = p.1),
        (Option.some.inj hb' : decodeNat (afterFrame b) = p.2)]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq, Nat.dist]
      omega
    simp only [gcInput_eq hn he hw, gcInput_eq hn hw he, hall, ek, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, Option.some.injEq, exists_eq_left', and_assoc]

private theorem polyVerify : IsPolyTime verify := by
  apply GraphHomomorphism.isPolyTime_verify (α := BandwidthInstance) (R := checkRaw)
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
  intro X W hx hw
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hg : IsPolyTime fun s => gap (firstFrame s) (afterFrame s) := by
    have h := combine Bool.or (polyNatLt (polyEncodeAdd ha polyFirstFrame) hb)
      (polyNatLt (polyEncodeAdd hb polyFirstFrame) ha)
    simpa only [gap, Function.comp_apply, decode_encodeNat] using h
  exact combine Bool.and (combine Bool.and (combine Bool.and
    ((StreamScan.polyPair (polyPack hn (polyPack he hn)) hw).comp isPolyTime_gcCheck)
    ((StreamScan.polyPair (polyPack hn (polyPack hw hn)) he).comp isPolyTime_gcCheck))
    (polyNatLt (polyConst []) hk)) (polyAllF hg hk hw)

private theorem short {x : List Bool} {n K : ℕ} {es ps : Pairs}
    (hx : bitDecode x = some (n, es, K)) (h : ok n n ps es = true) :
    (bitEncode ps).length ≤ x.length * (6 * x.length + 3) := by
  have hn : n.size ≤ x.length := by
    obtain ⟨b, r, rfl, hb, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hb : decodeNat b = n), List.length_append, length_delimit]
    exact (MaximumWeightConnectedSubgraph.size_decodeNat_le b).trans (by omega)
  have hl : ps.length = es.length := by
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  refine (pairs_bound (ps := ps) (n := n) ?_).trans
    (Nat.mul_le_mul (hl.le.trans (decoded_middle_list_length_le hx)) (by omega))
  intro p hp
  obtain ⟨ha, hb, -⟩ := (sound h).1.2 p hp
  exact ⟨ha.le, hb.le⟩

/-- **SEPARATION belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem separation_mem_NP :
    separationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := BandwidthInstance) x with
  | none => simp [separationDec, verify, hx]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [separationDec, hx, decide_eq_true_eq, verify_iff hx]
    constructor
    · rintro ⟨⟨hw, hk⟩, perm, hp, hd⟩
      obtain ⟨h, h'⟩ := ok_of_layout hw hp
      refine ⟨_, by simpa using short hx h', _, bitDecode_bitEncode _, h, h', hk, ?_⟩
      intro p hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact hd _ he
    · rintro ⟨w, -, ps, -, h, h', hk, hd⟩
      obtain ⟨perm, hp, rfl⟩ := exists_layout_of_ok h h'
      exact ⟨⟨(sound h).1, hk⟩, perm, hp, fun e he => hd _ (List.mem_map_of_mem he)⟩

end MetaMathlibExt.Complexity.NPComplete.Separation
