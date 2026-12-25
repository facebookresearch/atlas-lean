/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Score
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Counters
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Computing the interval graph

Enumerate the intervals first, then test all ordered pairs of their indices. The indices
refer to records in that list, not to distinct endpoint pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-- The output on unary parameters and an adjacency test. -/
def output (n k : ℕ) (adj : ℕ → ℕ → Bool) :=
  let q := scale (linkCount n)
  instanceOf (arcs q (n + 2) (links n adj))
    (bound q (n + 2) (linkCount n) (totalSpan n) (baseline n + k))

/-- Total map on bit strings. -/
def emit (x : Bits) :=
  bitEncode (output (unary true (unary false x)).length (unary true x).length (lookupEdge x))

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Computability

private abbrev Writes (f : Bits → List Pair) := IsPolyTime fun x => bitEncode (f x)

/-- Apply `IsPolyTime.comp` to a unary count after `polyAfterFrame`. -/
private theorem nextCount {n : Bits → ℕ} (hn : PolyCount n) :
    PolyCount fun x => n (afterFrame x) := polyAfterFrame.comp hn

/-- `PolyCount.length` for the payload of the first frame. -/
private theorem loopIndex : PolyCount fun x => (firstFrame x).length :=
  PolyCount.length polyFirstFrame

/-- Two applications of `polyPack`, one for the pair and one for the list cell. -/
private theorem consPair {a b : Bits → ℕ} {xs : Bits → List Pair} (ha : PolyCount a)
    (hb : PolyCount b) (hxs : Writes xs) : Writes fun x => (a x, b x) :: xs x :=
  polyPack (polyPack ha.binary hb.binary) hxs

/-- `polyConst` for the encoding of an empty list of pairs. -/
private theorem empty : Writes (fun _ => []) := polyConst []

/-- `polyAppend` for encoded lists, using `bitEncode_eq_flatMap`. -/
private theorem cat {f g : Bits → List Pair} (hf : Writes f) (hg : Writes g) :
    Writes fun x => f x ++ g x := by
  simp only [Writes, bitEncode_eq_flatMap, List.flatMap_append] at *
  exact polyAppend hf hg

/-- `PolynomialEncoding.polyFlatMapRange` for rows of encoded pairs. -/
private theorem rows {n : Bits → ℕ} {f : Bits → ℕ → List Pair} (hn : PolyCount n)
    (hf : Writes fun s => f (afterFrame s) (firstFrame s).length) :
    Writes fun x => (List.range (n x)).flatMap (f x) := by
  have h := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun x i => bitEncode (f x i)) hn hf
  simpa only [Writes, bitEncode_eq_flatMap, List.flatMap_assoc] using h

private theorem copies {n a b : Bits → ℕ} (hn : PolyCount n) (ha : PolyCount a)
    (hb : PolyCount b) : Writes fun x => List.replicate (n x) (a x, b x) := by
  have h := rows (f := fun x _ => [(a x, b x)]) hn
    (consPair (nextCount ha) (nextCount hb) empty)
  simpa only [← List.map_eq_flatMap, List.map_const', List.length_range] using h

private theorem fromRange {n : Bits → ℕ} {f : Bits → ℕ → Pair} (hn : PolyCount n)
    (hf : Writes fun s => [f (afterFrame s) (firstFrame s).length]) :
    Writes fun x => (List.range (n x)).map (f x) := by
  simpa only [List.map_eq_flatMap] using rows (f := fun x i => [f x i]) hn hf

private theorem polyNumber {n : Bits → ℕ} (hn : PolyCount n) :
    PolyCount fun x => linkCount (n x) :=
  ((hn.add (.const 1)).add hn).add (hn.mul (hn.mul (.const 3)))

private theorem polyScale {m : Bits → ℕ} (hm : PolyCount m) :
    PolyCount fun x => scale (m x) :=
  ((hm.mul hm).add ((PolyCount.const 10).mul hm)).add (.const 1)

private theorem polyPins {q : Bits → ℕ} (hq : PolyCount q) : PolyCount fun x => pins (q x) :=
  (PolyCount.const 8).mul hq

private theorem polyStart {q r : Bits → ℕ} (hq : PolyCount q) (hr : PolyCount r) :
    PolyCount fun x => start (q x) (r x) :=
  (((PolyCount.const 2).mul (polyPins hq)).add (.const 1)).mul hr

private theorem polyCenter {q r : Bits → ℕ} (hq : PolyCount q) (hr : PolyCount r) :
    PolyCount fun x => center (q x) (r x) :=
  (polyStart hq hr).add (polyPins hq)

private theorem polyBlock {q r : Bits → ℕ} (hq : PolyCount q) (hr : PolyCount r) :
    Writes fun x => block (q x) (r x) := by
  have hp := polyPins hq
  have hc := polyCenter hq hr
  have hs := polyStart hq hr
  have hl := (nextCount hs).add loopIndex
  have hu := (nextCount (hc.add (.const 1))).add loopIndex
  unfold block
  apply cat
  · apply cat
    · exact cat (copies hq hs hc) (copies hq hc (hc.add hp))
    · unfold points
      exact fromRange hp (consPair hl hl empty)
  · unfold points
    exact fromRange hp (consPair hu hu empty)

/-- `polyIte` for the unary strings representing two counts. -/
private theorem branchCount {b : Bits → Bool} {i j : Bits → ℕ} (hb : IsPolyTime b)
    (hi : PolyCount i) (hj : PolyCount j) : PolyCount fun x => if b x then i x else j x := by
  unfold PolyCount
  convert polyIte hb hi hj using 2 with x
  dsimp only
  split <;> rfl

private theorem polyBridges {n q : Bits → ℕ} (hn : PolyCount n) (hq : PolyCount q) :
    Writes fun x => (links (n x) (lookupEdge x)).map (bridge (q x)) := by
  have h0 := polyCenter hq (.const 0)
  have h1 := polyCenter hq (.const 1)
  simp only [links, List.map_append, List.map_replicate, List.map_map, List.map_flatMap]
  apply cat
  · apply cat
    · exact copies (hn.add (.const 1)) h0 h1
    · exact fromRange hn (consPair (nextCount h1)
        (polyCenter (nextCount hq) (loopIndex.add (.const 2))) empty)
  apply rows hn
  apply rows (nextCount hn)
  have i := nextCount loopIndex
  have j := loopIndex
  have lt := (i.add (.const 1)).le j
  have bit := polyLookup (polyAfterFrame.comp polyAfterFrame) i j
  have mid := branchCount (IsPolyTime.combine Bool.and lt bit) (i.add (.const 2)) (.const 1)
  have u := nextCount (nextCount h0)
  have v := polyCenter (nextCount (nextCount hq)) mid
  have w := polyCenter (nextCount (nextCount hq)) (j.add (.const 2))
  convert consPair u v (consPair v w (consPair u w empty)) using 2 with x
  simp only [triangle, bridge, List.map_cons, List.map_nil, Bool.and_eq_true,
    decide_eq_true_eq, Nat.succ_le_iff, Function.comp_apply]

private theorem polyArcs {n : Bits → ℕ} (hn : PolyCount n) :
    IsPolyTime fun x => bitEncode (arcs (scale (linkCount (n x))) (n x + 2)
      (links (n x) (lookupEdge x))) := by
  have hq := polyScale (polyNumber hn)
  unfold arcs blocks
  apply cat _ (polyBridges hn hq)
  exact rows (hn.add (.const 2)) (polyBlock (nextCount hq) loopIndex)

private def record (xs : List Pair) (i : ℕ) := frameAt (bitEncode i) (bitEncode xs)

private theorem fields (xs : List Pair) (i : ℕ) :
    (decodeNat (firstFrame (record xs i)), decodeNat (afterFrame (record xs i))) =
      xs.getD i (0, 0) := by
  have he : record xs i = (xs.map bitEncode).getD i [] := by
    unfold record frameAt
    rw [BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
      show undelimitBlocks (bitEncode xs) = some (xs.map bitEncode) from
        undelimitBlocks_flatten_delimit _]
  rw [he]
  by_cases h : i < xs.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by simpa using h),
      List.getElem_map]
    change (decodeNat (firstFrame (delimit (encodeNat xs[i].1) ++ encodeNat xs[i].2)),
      decodeNat (afterFrame (delimit (encodeNat xs[i].1) ++ encodeNat xs[i].2))) = _
    simp [decode_encodeNat]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt h)]
    rfl

private theorem polyMeet {xs : Bits → List Pair} {i j : Bits → ℕ} (hx : Writes xs)
    (hi : PolyCount i) (hj : PolyCount j) : IsPolyTime fun x =>
      meet ((xs x).getD (i x) (0, 0)) ((xs x).getD (j x) (0, 0)) := by
  have a := polyFrameAt hi.binary hx
  have b := polyFrameAt hj.binary hx
  have test := IsPolyTime.combine Bool.and
    (polyNotB (polyNatLt (b.comp polyAfterFrame) (a.comp polyFirstFrame)))
    (polyNotB (polyNatLt (a.comp polyAfterFrame) (b.comp polyFirstFrame)))
  convert test using 2 with x
  rw [← fields, ← fields]
  simp only [record, meet, Function.comp_apply, ← decide_not, not_lt]
  exact Bool.decide_and _ _

private theorem polyEdges {xs : Bits → List Pair} (hx : IsPolyTime fun x => bitEncode (xs x))
    (hl : PolyCount fun x => (xs x).length) : IsPolyTime fun x => bitEncode (edges (xs x)) := by
  unfold edges
  apply rows hl
  apply rows (nextCount hl)
  have i := nextCount loopIndex
  have j := loopIndex
  have h := polyMeet (xs := fun x => xs (afterFrame (afterFrame x)))
    ((polyAfterFrame.comp polyAfterFrame).comp hx) i j
  have keep := IsPolyTime.combine Bool.and ((i.add (.const 1)).le j) h
  convert polyIte keep (consPair i j empty) empty using 2 with x
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.succ_le_iff]
  split <;> rfl

theorem polyEmit : IsPolyTime emit := by
  let n := fun x => (unary true (unary false x)).length
  let k := fun x => (unary true x).length
  let m := fun x => linkCount (n x)
  let q := fun x => scale (m x)
  let xs := fun x => arcs (q x) (n x + 2) (links (n x) (lookupEdge x))
  have hu (a : Bool) : IsPolyTime (unary a) := polyScan _ _ _
  have hn : PolyCount n := PolyCount.length ((hu false).comp (hu true))
  have hk : PolyCount k := PolyCount.length (hu true)
  have hm : PolyCount m := polyNumber hn
  have hq : PolyCount q := polyScale hm
  have hp := polyPins hq
  have ht := hn.add (.const 2)
  have hl : PolyCount fun x => (xs x).length := by
    simp only [xs, arcs_length, links_length]
    exact (ht.mul (((hq.add hq).add hp).add hp)).add hm
  have hc := (hq.mul hq).add (((PolyCount.const 2).mul hq).mul hp)
  have hbase := (hn.add (.const 1)).add (hn.mul (hn.mul (.const 2)))
  have hb := ((ht.mul hc).add ((hm.mul hq).add ((hp.add hq).mul (polySpan hn)))).add
    (hp.mul (hbase.add hk))
  exact polyPack hl.binary (polyPack (polyEdges (xs := xs) (polyArcs hn) hl) hb.binary)

theorem emit_spec (k n : ℕ) (bs : Bits) (hl : bs.length = (pairs n).length) :
    emit (encodeKG k n bs) = bitEncode (output n k (adjBits n bs)) := by
  have he : links n (lookupEdge (encodeKG k n bs)) = links n (adjBits n bs) := by
    unfold links
    congr 1
    apply List.flatMap_congr
    intro i _
    apply List.flatMap_congr
    intro j hj
    by_cases h : i < j
    · rw [lookup_spec k n bs hl h (List.mem_range.mp hj)]
    · simp [h]
  simp only [emit, encodeKG, unary_spec, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
  unfold output
  rw [← encodeKG, he]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget
