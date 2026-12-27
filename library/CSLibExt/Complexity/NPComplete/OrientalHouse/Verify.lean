/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Certificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Ring

/-!
# ORIENTAL HOUSE lies in NP

Use polynomial readers on successfully decoded payloads. All quantifiers
scan actual lists, and the numeric comparisons operate on binary frames.
The board and certificate decoders must both succeed before a scan result
can accept. The support of a solution has at most the square of the input
length many cells, and the index supply can use that same bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId readsConst)
open Certificate

section

variable {α : Type} [BitstringEncoding α]
  {i : α → OrientalHouseInstance} {q : α → List (ℕ × ℕ)} {ix : α → List ℕ}
  {a b : α → ℕ × ℕ} {n m w t : α → ℕ}

private theorem pairTest (ha : Reads a) (hb : Reads b) : Tests fun x => a x = b x := by
  simp only [Prod.ext_iff]
  exact (ha.fst.eq hb.fst).and (ha.snd.eq hb.snd)

private theorem inkRead (hi : Reads i) (ha : Reads a) : Reads fun x => ink (i x) (a x) :=
  (hi.snd.snd.atD ha.fst []).atD ha.snd (0, 0)

private theorem moveTest (ha : Reads a) (hb : Reads b) (hd : Reads t) :
    Tests fun x => Move (a x) (b x) (t x) := by
  have one := readsConst (α := α) (1 : ℕ)
  exact ((hd.eq one).and ((hb.fst.addEq one ha.fst).and (hb.snd.eq ha.snd))).or
    (((hd.eq (readsConst 2)).and ((ha.fst.addEq one hb.fst).and (hb.snd.eq ha.snd))).or
    (((hd.eq (readsConst 3)).and ((hb.fst.eq ha.fst).and (hb.snd.addEq one ha.snd))).or
    ((hd.eq (readsConst 4)).and ((hb.fst.eq ha.fst).and (ha.snd.addEq one hb.snd)))))

private theorem visitTest (hi : Reads i) (hx : Reads ix) (hn : Reads n) (hq : Reads q)
    (ht : Reads t) : Tests fun x => VisitOK (i x) (ix x) (n x) (q x) (t x) := by
  unfold VisitOK SomeAt All point
  have e := inkRead hi (hq.atD ht (0, 0))
  have a := (readsId (α := α × ℕ)).snd
  have b := (readsId (α := (α × ℕ) × ℕ)).snd
  have j := (readsId (α := ((α × ℕ) × ℕ) × ℕ)).snd
  have js := hx.up (γ := ℕ) |>.up (γ := ℕ)
  have qs := hq.up (γ := ℕ) |>.up (γ := ℕ) |>.up (γ := ℕ)
  have pos := qs.atD j (0, 0)
  have cmp := (inkRead hi.up.up.up pos).fst.eq e.fst.up.up.up
  have one := readsConst (α := ((α × ℕ) × ℕ) × ℕ) (1 : ℕ)
  have prev := j.addEq one a.up.up
  have next := b.up.addEq one j
  refine BusRouting.Tests.imp (BusRouting.Tests.not (e.snd.eq (readsConst 0))) (hx.ex ?_)
  refine (a.lt hn.up).and (hx.up.ex ((b.lt hn.up.up).and ?_))
  refine (a.up.le ht.up.up).and ((ht.up.up.le b).and ((js.all ?_).and (js.ex ?_)))
  · exact BusRouting.Tests.imp (j.lt hn.up.up.up)
      (Tests.and (BusRouting.Tests.imp ((a.up.up.le j).and (j.le b.up)) cmp)
        (BusRouting.Tests.imp (prev.or next) (BusRouting.Tests.not cmp)))
  · exact (j.lt hn.up.up.up).and ((prev.and
      (moveTest pos (qs.atD a.up.up (0, 0)) e.snd.up.up.up)).or
      (next.and (moveTest (qs.atD b.up (0, 0)) pos e.snd.up.up.up)))

private theorem boardTest (hi : Reads i) (hm : Reads m) (hw : Reads w) (hx : Reads ix)
    (hq : Reads q) : Tests fun x => BoardOK (i x) (m x) (w x) (ix x) (q x) := by
  unfold BoardOK All
  have r := (readsId (α := α × ℕ)).snd
  have c := (readsId (α := (α × ℕ) × ℕ)).snd
  have p := (readsId (α := α × (ℕ × ℕ))).snd
  have row := (readsId (α := α × List (ℕ × ℕ))).snd
  have a := hi.fst
  have b := hi.snd.fst
  have table := hi.snd.snd
  refine (table.count hm).and (((readsConst 0).lt hm).and (((readsConst 0).lt hw).and ?_))
  refine (table.all ((row.count hw.up).and (row.all (readsId.snd.snd.le (readsConst 4))))).and ?_
  refine (a.fst.lt hm).and ((a.snd.lt hw).and ((b.fst.lt hm).and ((b.snd.lt hw).and ?_)))
  refine Tests.and (BusRouting.Tests.not (pairTest a b)) ((hq.all ?_).and ?_)
  · have e := (inkRead hi.up p).fst
    exact (p.fst.lt hm.up).and ((p.snd.lt hw.up).and (Tests.and
      (BusRouting.Tests.imp (e.eq (inkRead hi a).fst.up) (pairTest p a.up))
      (BusRouting.Tests.imp (e.eq (inkRead hi b).fst.up) (pairTest p b.up))))
  · exact hx.all (BusRouting.Tests.imp (r.lt hm.up) (hx.up.all
      (BusRouting.Tests.imp (c.lt hw.up.up) (hq.up.up.ex
        ((readsId.snd.fst.eq r.up.up).and (readsId.snd.snd.eq c.up))))))

private theorem pathTest (hi : Reads i) (hx : Reads ix) (hn : Reads n) (hq : Reads q) :
    Tests fun x => PathOK (i x) (ix x) (n x) (q x) := by
  unfold PathOK All point
  have t := (readsId (α := α × ℕ)).snd
  have j := (readsId (α := (α × ℕ) × ℕ)).snd
  have a := hq.up.atD t (0, 0)
  have b := hq.up.up.atD j (0, 0)
  refine (hq.count hn).and (((readsConst 0).lt hn).and
    ((pairTest (hq.atD (readsConst 0) (0, 0)) hi.fst).and (hx.all ?_)))
  refine BusRouting.Tests.imp (t.lt hn.up) (Tests.and ?_
    ((visitTest hi.up hx.up hn.up hq.up t).and (hx.up.all ?_)))
  · exact BusRouting.Tests.imp (t.addEq (readsConst 1) hn.up) (pairTest a hi.snd.fst.up)
  · refine BusRouting.Tests.imp (j.lt hn.up.up) (Tests.and
      (BusRouting.Tests.imp (pairTest a.up b) (t.up.eq j)) ?_)
    exact BusRouting.Tests.imp (t.up.addEq (readsConst 1) j)
      ((readsConst ([1, 2, 3, 4] : List ℕ)).ex (moveTest a.up.up b.up readsId.snd))

private theorem acceptTest : Tests fun x : OrientalHouseInstance × Data => Accept x.1 x.2 := by
  have p := readsId (α := OrientalHouseInstance × Data)
  have m := p.snd.fst
  have w := p.snd.snd.fst
  have n := p.snd.snd.snd.fst
  have ix := p.snd.snd.snd.snd.fst
  have q := p.snd.snd.snd.snd.snd
  have a := (readsId (α := (OrientalHouseInstance × Data) × ℕ)).snd
  exact (ix.all ((a.eq (readsConst 0)).or (ix.up.ex
    (readsId.snd.addEq (readsConst 1) a.up)))).and (Tests.and (GeodeticSet.Tests.mem m ix)
    (Tests.and (GeodeticSet.Tests.mem w ix) (Tests.and (GeodeticSet.Tests.mem n ix)
    ((boardTest p.fst m w ix q).and (pathTest p.fst ix n q)))))

end

private abbrev Bits := List Bool

private def verify (t : Bits → Bool) (p : Bits × Bits) :=
  (bitDecode (α := OrientalHouseInstance) p.1).isSome && (bitDecode (α := Data) p.2).isSome &&
    t (delimit p.1 ++ p.2)

private theorem fast {t : Bits → Bool} (ht : IsPolyTime t) : IsPolyTime (verify t) := by
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have grid := polyDecodable_list (polyDecodable_list pair)
  have board : PolyDecodable OrientalHouseInstance :=
    polyDecodable_prod pair (polyDecodable_prod pair grid)
  have body := polyDecodable_prod (polyDecodable_list nat) (polyDecodable_list pair)
  have cert : PolyDecodable Data :=
    polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat body))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have y := polyAfterFrame.comp hu
  refine polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (board _ x) (cert _ y)) ((polyPack x y).comp ht)) ?_
  rintro ⟨s, w⟩
  have eq : bitEncode (s, w) = delimit (bitEncode s) ++ bitEncode w := rfl
  simp only [verify, eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

private theorem short {i : OrientalHouseInstance} {x : Bits} (h : bitDecode x = some i)
    {s z : Cell i} {u : (Grid i).Walk s z} (hu : u.IsHamiltonian) :
    let k := (x.length + 1) ^ 2
    rows i ≤ k ∧ cols i ≤ k ∧ u.support.length ≤ k ∧
      (bitEncode (ofPath u.support k)).length ≤ 40 * (x.length + 1) ^ 4 := by
  intro k
  have hg := (decode_pair_fields (decode_pair_fields h).2).2
  have hlen := (length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)
  have hr : rows i ≤ x.length := (decoded_list_length_le hg).trans hlen
  have hc : cols i ≤ x.length := by
    have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hg
    apply le_trans _ (hs.trans hlen)
    unfold cols
    cases i.2.2 <;> simp
  have hl : u.support.length ≤ x.length * x.length := by
    simp only [hu.length_support, Cell, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hr hc
  have hk : x.length ≤ k := by dsimp only [k]; nlinarith
  have hq : u.support.length ≤ k := hl.trans (by dsimp only [k]; nlinarith)
  refine ⟨hr.trans hk, hc.trans hk, hq, ?_⟩
  have coordsSize (p) (hp : p ∈ u.support.map coords) : (bitEncode p).length ≤ 3 * k + 1 := by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
    have row := Nat.size_le.mpr ((z.1.isLt.trans_le (hr.trans hk)).trans Nat.lt_two_pow_self)
    have col := Nat.size_le.mpr ((z.2.isLt.trans_le (hc.trans hk)).trans Nat.lt_two_pow_self)
    simp only [BinaryNatEncoding.bitEncode_pair_nat_length, coords]
    omega
  have pairs := (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ coordsSize).trans
    (Nat.mul_le_mul_right _ (by simpa using hq : (u.support.map coords).length ≤ k))
  have indices := bounded_nat_list_encode_length_le (List.range (k + 1)) (k + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have size {n} (hn : n ≤ k) : Nat.size n ≤ k := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have a := size (hr.trans hk)
  have b := size (hc.trans hk)
  have c := size hq
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α) (r : β) :
      (bitEncode (p, r)).length = 2 * (bitEncode p).length + 1 + (bitEncode r).length := by
    change (delimit (bitEncode p) ++ bitEncode r).length = _
    rw [List.length_append, length_delimit]
  simp only [ofPath, pair, BinaryNatEncoding.length_bitEncode]
  have lower : 1 ≤ k := by dsimp only [k]; nlinarith
  rw [show (x.length + 1) ^ 4 = k ^ 2 by dsimp only [k]; ring]
  nlinarith

/-- Every accepted ORIENTAL HOUSE input has a polynomially bounded, polynomial-time
checkable certificate. Undecodable and malformed instances are rejected. -/
public theorem mem_NP : orientalHouseDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  classical
  obtain ⟨test, ht, agree⟩ := acceptTest
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 4, verify test, fast ht, fun x => ?_⟩
  cases h : bitDecode (α := OrientalHouseInstance) x with
  | none => simp [orientalHouseDec, h, verify]
  | some i =>
    simp only [orientalHouseDec, h, decide_eq_true_eq]
    constructor
    · rintro ⟨wf, s, z, hs, hz, u, hu, ha⟩
      obtain ⟨hr, hc, hn, bound⟩ := short h hu
      let c := ofPath u.support ((x.length + 1) ^ 2)
      refine ⟨bitEncode c, by simpa [c] using bound, ?_⟩
      simp only [verify, h, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (agree _ _ (EnvyFreeAllocation.decode_pair_delimit h (bitDecode_bitEncode c))).mpr
        (Certificate.complete wf hs hz u hu ha hr hc hn)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Data) w with
      | none => simp [verify, hw] at hv
      | some c =>
        exact Certificate.sound ((agree _ _ (EnvyFreeAllocation.decode_pair_delimit h hw)).mp
          (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
