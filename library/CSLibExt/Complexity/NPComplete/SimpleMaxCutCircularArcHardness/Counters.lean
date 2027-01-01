/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Signals
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Reading the unary graph code

Use the existing edge-list converter to look up the adjacency bits. Only the two leading
unary fields serve as loop bounds, not numbers read from binary records.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability

/-- Input to a transducer. -/
abbrev Bits := List Bool

/-- Read the initial unary field or skip it and its delimiter. -/
def unary (take : Bool) : Bits → Bits := scan (fun (q : Bool) b =>
  (q && b, if (if take then q && b else !q) then [b] else [])) (fun _ => []) true

/-- Test membership of an oriented pair in the converted edge list. -/
def lookupEdge (x : Bits) (i j : ℕ) : Bool :=
  anyF (fun a b => decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))) (bitEncode (i, j))
    (firstFrame (afterFrame
      (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest x)))

open Cslib.Complexity.DensestKSubgraph.Internal

theorem unary_spec (take : Bool) (k : ℕ) (x : Bits) :
    unary take (List.replicate k true ++ false :: x) =
      if take then List.replicate k true else x := by
  let step := fun (q b : Bool) => (q && b, if (if take then q && b else !q) then [b] else [])
  have rest (ys : Bits) : scan step (fun _ => []) false ys = if take then [] else ys := by
    induction ys with
    | nil => cases take <;> rfl
    | cons b ys ih => cases take <;> simp_all [step, scan]
  change scan step (fun _ => []) true _ = _
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan]
    cases take <;> simpa [step] using rest x
  | succ k ih => cases take <;> simpa [step, List.replicate_succ, scan] using ih

private theorem pair_fields (e : Pair) :
    decodeNat (firstFrame (bitEncode e)) = e.1 ∧ decodeNat (afterFrame (bitEncode e)) = e.2 := by
  change decodeNat (firstFrame (delimit (encodeNat e.1) ++ encodeNat e.2)) = e.1 ∧
    decodeNat (afterFrame (delimit (encodeNat e.1) ++ encodeNat e.2)) = e.2
  simp [decode_encodeNat]

theorem lookup_spec (k n : ℕ) (bs : Bits) (hl : bs.length = (pairs n).length)
    {i j : ℕ} (h : i < j) (hj : j < n) :
    lookupEdge (encodeKG k n bs) i j = adjBits n bs i j := by
  let es := CliqueCorrect.edgesOfBits n bs
  have fields : firstFrame (afterFrame (CliqueCorrect.cliqueToDensest (encodeKG k n bs))) =
      bitEncode es := by
    simp only [CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hl, ↓reduceIte]
    change firstFrame (afterFrame (delimit _ ++ (delimit (bitEncode es) ++ _))) = _
    simp
  have blocks : undelimitBlocks (bitEncode es) = some (es.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  rw [Bool.eq_iff_iff, ← CliqueCorrect.mem_edges hl h hj, lookupEdge, fields, anyF, blocks]
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, (pair_fields _).1,
    (pair_fields _).2, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, rfl, rfl⟩
    exact he
  · exact fun he => ⟨(i, j), he, rfl, rfl⟩

theorem polyLookup {x : Bits → Bits} {i j : Bits → ℕ} (hx : IsPolyTime x)
    (hi : PolyCount i) (hj : PolyCount j) : IsPolyTime fun s => lookupEdge (x s) (i s) (j s) := by
  unfold lookupEdge
  apply polyAnyF _ (polyPack hi.binary hj.binary)
    (((hx.comp CliqueReduction.isPolyTime_cliqueToDensest).comp polyAfterFrame).comp polyFirstFrame)
  exact IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

/-- `PolynomialEncoding.polyFlatMapRange` with one unary output per summand. -/
private theorem polySum {n : Bits → ℕ} (hn : PolyCount n) (f : ℕ → ℕ)
    (hf : PolyCount fun s => f (firstFrame s).length) :
    PolyCount fun x => tally (List.range (n x)) f := by
  have h := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun _ i => List.replicate (f i) false) hn hf
  unfold PolyCount
  convert h using 2 with x
  change List.replicate (tally (List.range (n x)) f) false = _
  induction List.range (n x) with
  | nil => rfl
  | cons i l ih => rw [tally_cons, List.replicate_add, ih, List.flatMap_cons]

theorem polySpan {n : Bits → ℕ} (hn : PolyCount n) : PolyCount fun x => totalSpan (n x) := by
  have i := PolyCount.length polyFirstFrame
  have a := polySum hn (fun j => j + 1) (i.add (.const 1))
  have b := polySum hn (fun j => 2 * (j + 2)) ((PolyCount.const 2).mul (i.add (.const 2)))
  exact ((hn.add (.const 1)).add a).add (hn.mul b)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget
