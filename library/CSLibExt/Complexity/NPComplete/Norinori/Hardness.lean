/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Dense
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Emitting the Norinori board in polynomial time

The nested loops emit a self-delimiting block for each row and, within it, a block for
each binary label. To choose a tile we inspect the column index and one slot in the dense
formula. A lookup on the fixed set of local coordinates then gives the room number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Code

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse renaming Bits → Word
open Cslib.Complexity (isPolyTime_id)
open Reduction Assembly Tile

private theorem polyPair {f g : Word → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun x => pair (f x) (g x) := by
  have sum : Unary fun x => f x + g x := by
    simpa only [Unary, zeros, List.replicate_add] using StreamScan.polyAppend hf hg
  simpa only [pair, Unary, zeros, List.replicate_add] using
    StreamScan.polyAppend (sum.mul sum) hf

private theorem chooseTile {w : Word → Word} {i j z : Word → ℕ} (hw : IsPolyTime w)
    (hi : Unary i) (hj : Unary j) (hz : Unary z) (b : ∀ x, z x < 441) :
    Unary fun x => num (tile (slots (w x) (i x) (j x))) (z x) := by
  have t (s : Option Bool) := hz.table (num (tile s)) 441 b
  have u := polySlot hw hi hj
  unfold Unary
  convert polyIte (u.comp polyIsEmpty) (t none)
    (polyIte (polyHead u) (t (some true)) (t (some false))) using 2 with x
  have switch (s : Option Bool) : zeros (num (tile s) (z x)) =
      if s.toList.isEmpty then zeros (num (tile none) (z x))
      else if s.toList.headD false then zeros (num (tile (some true)) (z x))
      else zeros (num (tile (some false)) (z x)) := by
    match s with
    | none | some true | some false => rfl
  exact switch _

private theorem polyRoom {w : Word → Word} {i j z : Word → ℕ} (hw : IsPolyTime w)
    (hi : Unary i) (hj : Unary j) (hz : Unary z) (b : ∀ x, z x < 441) :
    Unary fun x => num (layer ((w x).length + 1) (slots (w x)) (i x) (j x)) (z x) := by
  have hn : Unary fun x => (w x).length + 1 := by
    simpa [Unary, zeros, Function.comp_def] using
      (StreamScan.polyAppend hw (polyConst [false])).comp (polySize Polynomial.X)
  have prev : Unary fun x => j x - 1 := by
    simpa [Unary, zeros, Function.comp_def] using IsPolyTime.comp hj polyTail
  have hslot := chooseTile hw (hi.mod hn (fun _ => Nat.succ_pos _)) prev hz b
  have test := IsPolyTime.combine Bool.or (polyNatEq hj.enc (polyConst (encodeNat 0)))
    (polyNatLt hn.enc hj.enc)
  simp only [decode_encodeNat] at test
  have capU := hz.table (num cap) 441 b
  unfold Unary
  convert polyIte test capU hslot using 2 with x
  simp only [layer, Bool.or_eq_true, decide_eq_true_eq, apply_ite (fun r => num r (z x)),
    apply_ite zeros]

private theorem polyEntry {w : Word → Word} {a b : Word → ℕ} (hw : IsPolyTime w)
    (ha : Unary a) (hb : Unary b) :
    Unary fun x => entry (layer ((w x).length + 1) (slots (w x))) (a x, b x) := by
  have h : Unary fun _ => 21 := polyConst (zeros 21)
  have hp : ∀ _ : Word, 0 < (21 : ℕ) := fun _ => by decide
  have i := ha.div h hp
  have j := hb.div h hp
  have z : Unary fun x => offset (a x, b x) := by
    simpa only [offset, Unary, zeros, List.replicate_add] using
      StreamScan.polyAppend ((ha.mod h hp).mul h) (hb.mod h hp)
  exact polyPair i (polyPair j (polyRoom hw i j z (fun x => offset_lt (a x, b x))))

private theorem polyBlock {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime fun x => delimit (f x) := by
  simpa using polyPack hf (polyConst [])

private theorem encodeRange {α : Type} [BitstringEncoding α] (m : ℕ) (f : ℕ → α) :
    bitEncode ((List.range m).map f) =
      (List.range m).flatMap fun i => delimit (bitEncode (f i)) := by
  change ((((List.range m).map f).map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem polyRange {α : Type} [BitstringEncoding α] {m : Word → ℕ} {f : Word → ℕ → α}
    (hm : Unary m)
    (hf : IsPolyTime fun x => bitEncode (f (afterFrame x) (firstFrame x).length)) :
    IsPolyTime fun x => bitEncode ((List.range (m x)).map (f x)) := by
  simp only [encodeRange]
  exact polyFlatMapRange (n := m) (f := fun x i => delimit (bitEncode (f x i))) hm (polyBlock hf)

private def output (x : Word) := bitEncode (make (x.length + 1) (slots x))

private theorem polyOutput : IsPolyTime output := by
  have hn : Unary fun x => x.length + 1 := by
    simpa [Unary, zeros, Function.comp_def] using
      (StreamScan.polyAppend isPolyTime_id (polyConst [false])).comp (polySize Polynomial.X)
  have hk : Unary fun x => x.length + 1 + 2 := by
    simpa only [Unary, zeros, List.replicate_add] using
      StreamScan.polyAppend hn (polyConst (zeros 2))
  have side : Unary fun _ => 21 := polyConst (zeros 21)
  unfold output make board
  apply polyRange ((hk.mul hn).mul side)
  apply polyRange (m := fun x => ((afterFrame x).length + 1 + 2) * 21)
    (polyAfterFrame.comp (hk.mul side))
  have col : Unary fun t => (firstFrame t).length := by
    simpa [Unary, zeros, Function.comp_def] using polyFirstFrame.comp (polySize Polynomial.X)
  have row : Unary fun t => (firstFrame (afterFrame t)).length := polyAfterFrame.comp col
  exact (polyEntry (polyAfterFrame.comp polyAfterFrame) row col).enc

private theorem output_eq (x : Word) : denseSatDec x = norinoriDec (output x) := by
  classical
  obtain ⟨hw, he⟩ := correct (S := slots x) (Nat.succ_pos x.length)
  simp only [output, norinoriDec, bitDecode_bitEncode, denseSatDec]
  simp [hw, he, slots_iff]

public theorem hard : Cslib.Complexity.NPHard norinoriDec := by
  intro L hL
  obtain ⟨f, hf, h⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L hL
  exact ⟨output ∘ f, hf.comp polyOutput, fun x => (h x).trans (output_eq (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.Norinori.Code
