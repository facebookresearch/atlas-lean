/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Frame
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time construction of the encoded tree
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

open Vertex

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open PolyCount (const)

private abbrev Word := List Bool

/-- For `m` rows of `n` variables, read positive and negative bits in
row-major order, positive first in each pair, defaulting to false beyond the input. -/
def fromMask (n m : ℕ) (bits : List Bool) : Table :=
  ⟨n, m, fun i b j => bits.getD (j * (2 * n) + (2 * i + (!b).toNat)) false⟩

/-- Emit a zero for a one before the first zero and nothing otherwise.
The next state records whether a zero has been seen. -/
def runStep (past b : Bool) : Bool × List Bool :=
  if past then (true, []) else if b then (false, [false]) else (true, [])

/-- Copy the current bit if a zero was already seen and emit nothing otherwise.
The next state records whether a zero has been seen. -/
def skipStep (past b : Bool) : Bool × List Bool :=
  if past then (true, [b]) else (!b, [])

/-- Unary length of the first run of ones, represented by zeros. -/
def run := scan runStep (fun _ => []) false
/-- Suffix following the first zero, or empty if no zero occurs. -/
def skipHeader := scan skipStep (fun _ => []) false

/-- Parse two unary fields terminated by zero and a raw literal mask. The
empty input yields a table with no rows or variables. -/
def parse (w : List Bool) : Table :=
  fromMask (run w).length (run (skipHeader w)).length (skipHeader (skipHeader w))

private theorem fields (n : ℕ) (w : Word) :
    run (List.replicate n true ++ false :: w) = List.replicate n false ∧
    skipHeader (List.replicate n true ++ false :: w) = w := by
  induction n with
  | zero =>
    have h₁ : scan runStep (fun _ => []) true w = [] := by
      induction w with
      | nil => rfl
      | cons b w ih => simp [scan, runStep, ih]
    have h₂ : scan skipStep (fun _ => []) true w = w := by
      clear h₁
      induction w with
      | nil => rfl
      | cons b w ih => simp [scan, skipStep, ih]
    simp [run, skipHeader, scan, runStep, skipStep, h₁, h₂]
  | succ n ih =>
    unfold run skipHeader at *
    simp [List.replicate_succ, scan, runStep, skipStep, ih]

/-- Parsing runs of `n` and `m` ones, each terminated by a zero, uses the remaining bits as
the literal mask for `n` variables and `m` rows. -/
theorem parse_fields (n m : ℕ) (bits : List Bool) :
    parse (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      fromMask n m bits := by
  rw [parse, (fields n _).1, (fields n _).2, (fields m _).1, (fields m _).2,
    List.length_replicate, List.length_replicate]

/-- Apply `polyTail` to the unary count, with zero fixed. -/
private theorem pred_count {n : Word → ℕ} (h : PolyCount n) :
    PolyCount (fun x => n x - 1) := by
  unfold PolyCount at *
  simpa only [Function.comp_def, List.tail_replicate] using h.comp polyTail

/-- Specialize `polyFrameAt` to a Boolean list with a unary-computable index
and default false outside the list. -/
private theorem bit_get {f : Word → Word} {n : Word → ℕ} (hf : IsPolyTime f)
    (hn : PolyCount n) : IsPolyTime (fun x => (f x).getD (n x) false) := by
  have h := polyHead (polyFrameAt hn.binary (hf.comp polyEncode))
  convert h using 2 with x
  have he : undelimitBlocks (bitEncode (f x)) = some ((f x).map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [Function.comp_apply, frameAt, he, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (f x)[n x]? <;> rfl

private theorem poly_run : IsPolyTime run := polyScan _ _ _
private theorem poly_skip : IsPolyTime skipHeader := polyScan _ _ _

namespace Emit

variable {w : List Bool → List Bool} (hw : IsPolyTime w)

include hw

private theorem cols : PolyCount (fun x => (parse (w x)).cols) :=
  (PolyCount.length (hw.comp poly_run)).add (const 3)

private theorem rows : PolyCount (fun x => (parse (w x)).m) :=
  PolyCount.length ((hw.comp poly_skip).comp poly_run)

private theorem start : PolyCount (fun x => (parse (w x)).start) :=
  ((const 4).mul (cols hw)).add (const 4)

private theorem width : PolyCount (fun x => (parse (w x)).width) :=
  (start hw).add ((cols hw).mul ((const 2).mul ((rows hw).mul (const 2))))

private theorem teeth : PolyCount (fun x => (parse (w x)).teethEnd) :=
  ((width hw).add (const 1)).add ((width hw).mul (const 2))

private theorem hubs : PolyCount (fun x => (parse (w x)).hubsEnd) :=
  (teeth hw).add ((cols hw).mul ((const 2).mul ((rows hw).add (const 3))))

private theorem leaves : PolyCount (fun x => (parse (w x)).leavesEnd) :=
  (hubs hw).add ((cols hw).mul ((const 2).mul (((rows hw).add (const 2)).mul (const 2))))

private theorem size : PolyCount (fun x => (parse (w x)).size) :=
  (leaves hw).add ((cols hw).mul ((const 2).mul ((rows hw).mul (const 2))))

variable {i j : List Bool → ℕ} (hi : PolyCount i) (hj : PolyCount j)

include hi hj in
private theorem active (b s : Bool) :
    IsPolyTime (fun x => (parse (w x)).active (i x) b (j x) s) := by
  have hn := PolyCount.length (hw.comp poly_run)
  have hz := const 0
  have hd := hn.add (const 1)
  have hg := hn.add (const 2)
  have hm := (hw.comp poly_skip).comp poly_skip
  have hk := (hj.mul ((const 2).mul hn)).add
    (((const 2).mul (pred_count hi)).add (const (!b).toNat))
  have hbit := bit_get hm hk
  have hit := polyIteB (hi.eq hz) (PolyTime.const false)
    (polyIteB (hi.eq hg) (PolyTime.const false) (polyIteB (hi.eq hd) (PolyTime.const b) hbit))
  have h := polyIteB (hi.eq hz) (PolyTime.const true) (polyIteB (hi.eq hg) (PolyTime.const true)
    (polyIteB (PolyTime.const s) (PolyTime.const false) (polyNotB hit)))
  simp only [decide_eq_true_eq] at h
  exact h

omit hw in
private theorem poly_offset {h : Word → ℕ} (hh : PolyCount h) (hi : PolyCount i) (b : Bool) :
    PolyCount (fun x => offset (h x) (i x) b) :=
  (hi.mul ((const 2).mul hh)).add ((const b.toNat).mul hh)

include hi in
private theorem tooth_num (b : Bool) :
    PolyCount (fun x => (parse (w x)).label (tooth (i x) b)) :=
  (((const 1).add ((width hw).add (const 1))).add (hi.mul (const 2))).add (const b.toNat)

include hi hj in
private theorem hub_num (b : Bool) :
    PolyCount (fun x => (parse (w x)).label (hub (i x) b (j x))) :=
  (((const 1).add (teeth hw)).add (poly_offset ((rows hw).add (const 3)) hi b)).add hj

include hi hj in
private theorem leaf_num (b s : Bool) :
    PolyCount (fun x => (parse (w x)).label (leaf (i x) b (j x) s)) :=
  ((((const 1).add (hubs hw)).add
    (poly_offset (((rows hw).add (const 2)).mul (const 2)) hi b)).add
      (hj.mul (const 2))).add (const s.toNat)

include hi hj in
private theorem flag_num (b s : Bool) :
    PolyCount (fun x => (parse (w x)).label (flag (i x) b (j x) s)) :=
  ((((const 1).add (leaves hw)).add (poly_offset ((rows hw).mul (const 2)) hi b)).add
    (hj.mul (const 2))).add (const s.toNat)

include hi hj in
private theorem spare_num (b s : Bool) :
    PolyCount (fun x => (parse (w x)).spare (i x) b (j x) s) :=
  (start hw).add ((poly_offset ((rows hw).mul (const 2)) hi b).add
    ((hj.mul (const 2)).add (const s.toNat)))

private def edge (t : Table) (v : Vertex) : Word :=
  delimit (bitEncode (t.label v, t.label (t.parent v)))

omit hw in
private theorem pair {a b : Word → ℕ} (ha : PolyCount a)
    (hb : IsPolyTime fun x => bitEncode (b x)) :
    IsPolyTime (fun x => delimit (bitEncode (a x, b x))) := by
  have h := polyPack (polyPack ha.binary hb) (polyConst [])
  simp only [List.append_nil] at h
  exact h

include hi in
omit hw in
private theorem bar_edge :
    IsPolyTime (fun x => edge (parse (w x)) (bar (i x + 1))) := by
  simp only [edge, Table.label, Table.parent, Nat.add_sub_cancel]
  exact pair (hi.add (const 1)) hi.binary

include hi in
private theorem tooth_edge (b : Bool) :
    IsPolyTime (fun x => edge (parse (w x)) (tooth (i x) b)) :=
  pair (tooth_num hw hi b) (hi.add (const 1)).binary

include hi hj in
private theorem hub_edge (b : Bool) :
    IsPolyTime (fun x => edge (parse (w x)) (hub (i x) b (j x))) := by
  unfold edge
  apply pair (hub_num hw hi hj b)
  have h := polyIte (hj.eq (const 0))
    (tooth_num hw ((const 2).add ((const 4).mul hi)) b).binary
    (hub_num hw hi (pred_count hj) b).binary
  convert h using 2 with x
  cases j x <;> simp [Table.parent, station]

include hi hj in
private theorem leaf_edge (b s : Bool) :
    IsPolyTime (fun x => edge (parse (w x)) (leaf (i x) b (j x) s)) :=
  pair (leaf_num hw hi hj b s) (hub_num hw hi hj b).binary

include hi hj in
private theorem flag_edge (b s : Bool) :
    IsPolyTime (fun x => edge (parse (w x)) (flag (i x) b (j x) s)) := by
  unfold edge
  apply pair (flag_num hw hi hj b s)
  have h := polyIte (active hw hi hj b s)
    (leaf_num hw hi (hj.add (const 1)) b s).binary
    (tooth_num hw (spare_num hw hi hj b s) true).binary
  convert h using 2 with x
  rw [Table.parent]
  split <;> rfl

private theorem arms (f : Table → ℕ → Bool → List Vertex)
    (hf : ∀ {z : Word → Word} {k : Word → ℕ}, IsPolyTime z → PolyCount k → ∀ b,
      IsPolyTime fun x => (f (parse (z x)) (k x) b).flatMap (edge (parse (z x)))) :
    IsPolyTime fun x =>
      ((parse (w x)).arms (f (parse (w x)))).flatMap (edge (parse (w x))) := by
  simp only [Table.arms, List.flatMap_assoc, List.flatMap_append]
  apply polyFlatMapRange (cols hw)
  have hz := polyAfterFrame.comp hw
  have hk := PolyCount.length polyFirstFrame
  exact polyAppend (hf hz hk false) (hf hz hk true)

private theorem bars : IsPolyTime fun x =>
    ((List.range ((parse (w x)).width + 1)).map fun k => bar (k + 1)).flatMap
      (edge (parse (w x))) := by
  simp only [List.flatMap_map]
  apply polyFlatMapRange ((width hw).add (const 1))
  exact bar_edge (PolyCount.length polyFirstFrame)

private theorem teeth_edges : IsPolyTime fun x =>
    ((List.range (parse (w x)).width).flatMap fun i => [tooth i false, tooth i true]).flatMap
      (edge (parse (w x))) := by
  simp only [List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply polyFlatMapRange (width hw)
  have ht := tooth_edge (polyAfterFrame.comp hw) (PolyCount.length polyFirstFrame)
  exact polyAppend (ht false) (ht true)

private theorem hub_edges : IsPolyTime fun x =>
    ((parse (w x)).arms fun i b => (List.range ((parse (w x)).m + 3)).map (hub i b)).flatMap
      (edge (parse (w x))) := by
  apply arms hw (fun t i b => (List.range (t.m + 3)).map (hub i b))
  intro z k hz hk b
  simp only [List.flatMap_map]
  apply polyFlatMapRange ((rows hz).add (const 3))
  exact hub_edge (polyAfterFrame.comp hz) (i := fun x => k (afterFrame x))
    (polyAfterFrame.comp (show IsPolyTime _ from hk)) (PolyCount.length polyFirstFrame) b

private theorem leaf_edges : IsPolyTime fun x =>
    ((parse (w x)).arms fun i b => (List.range ((parse (w x)).m + 2)).flatMap fun r =>
      [leaf i b r false, leaf i b r true]).flatMap (edge (parse (w x))) := by
  apply arms hw (fun t i b => (List.range (t.m + 2)).flatMap fun r =>
    [leaf i b r false, leaf i b r true])
  intro z k hz hk b
  simp only [List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply polyFlatMapRange ((rows hz).add (const 2))
  have hp := leaf_edge (polyAfterFrame.comp hz) (i := fun x => k (afterFrame x))
    (polyAfterFrame.comp (show IsPolyTime _ from hk)) (PolyCount.length polyFirstFrame) b
  exact polyAppend (hp false) (hp true)

private theorem flag_edges : IsPolyTime fun x =>
    ((parse (w x)).arms fun i b => (List.range (parse (w x)).m).flatMap fun j =>
      [flag i b j false, flag i b j true]).flatMap (edge (parse (w x))) := by
  apply arms hw (fun t i b => (List.range t.m).flatMap fun j =>
    [flag i b j false, flag i b j true])
  intro z k hz hk b
  simp only [List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply polyFlatMapRange (rows hz)
  have hp := flag_edge (polyAfterFrame.comp hz) (i := fun x => k (afterFrame x))
    (polyAfterFrame.comp (show IsPolyTime _ from hk)) (PolyCount.length polyFirstFrame) b
  exact polyAppend (hp false) (hp true)

end Emit

/-- Parsing the unary fields and mask and writing the canonically encoded tree
is polynomial-time on all input words. -/
theorem poly_tree : IsPolyTime (fun w => bitEncode (parse w).tree) := by
  have hw : IsPolyTime (fun w : Word => w) := PolyTime.polyId
  have he : IsPolyTime (fun w => bitEncode (parse w).tree.2) := by
    simp only [Table.tree,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
    simp only [Table.children,
      List.flatMap_append]
    exact polyAppend (polyAppend (polyAppend (polyAppend (Emit.bars hw) (Emit.teeth_edges hw))
      (Emit.hub_edges hw)) (Emit.leaf_edges hw)) (Emit.flag_edges hw)
  exact polyPack ((const 1).add (Emit.size hw)).binary he

end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb
