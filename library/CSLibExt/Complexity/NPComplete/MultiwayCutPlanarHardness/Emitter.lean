/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Paths
public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.EdgeStream
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-! # Emitting the subdivided graph on a padded incidence matrix -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MultiwayCut (MultiwayCutInstance MultiwayCutFeasible)

/-- The empty conjunction is represented by a single isolated terminal. -/
def trivialCut : MultiwayCutInstance := (1, [], [0], 1)

/-- The single-vertex instance with one terminal, no edges and budget one is well formed and
feasible for planar multiway cut. -/
theorem trivialCut_yes : WellFormed trivialCut ∧ MultiwayCutFeasible trivialCut := by
  have hd : Drawable [] := by
    intro n
    refine ⟨fun i => (i, 0), ?_, by simp, by simp⟩
    intro i _ j _ eq
    exact Nat.cast_injective (Prod.mk.inj eq).1
  obtain ⟨hw, hf⟩ := subdivide_spec (n := 1) (k := 1) (t := 1) (by decide) (by decide)
    (by decide) (by simp) hd
  exact ⟨hw, hf.mpr ⟨fun _ => 0, ⟨by simp, by intro j hj; change 0 = j; omega⟩, by decide⟩⟩

/-- The empty input maps to the isolated terminal. Otherwise read two unary fields and use
the remaining bits as the mask, taking a missing field or a missing suffix to be empty. -/
def emit (w : List Bool) : List Bool :=
  let n := (w.takeWhile id).length
  let rest := (w.dropWhile id).tail
  let m := (rest.takeWhile id).length
  let bits := (rest.dropWhile id).tail
  if w.isEmpty then bitEncode trivialCut else bitEncode (Board.mk m n bits).output

/-- Given `n` ones and a zero, then `m` ones and a zero, `emit` encodes the output of the board
with `m` rows, `n` variables and the remaining bits as its mask. -/
theorem emit_padded (n m : ℕ) (bits : List Bool) :
    emit (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      bitEncode (Board.mk m n bits).output := by
  simp [emit]

private theorem header : IsPolyTime (fun w : List Bool => w.takeWhile id) ∧
    IsPolyTime (fun w : List Bool => (w.dropWhile id).tail) := by
  let step := fun (q a : Bool) => (q && a, if q then if a then [true] else [] else [])
  let rest := fun (q a : Bool) => (q && a, if q then [] else [a])
  have he (w : List Bool) : scan step (fun _ => []) false w = [] ∧
      scan rest (fun _ => []) false w = w := by
    induction w with
    | nil => simp [scan]
    | cons a w ih => simp [scan, step, rest, ih]
  have hx (w : List Bool) : scan step (fun _ => []) true w = w.takeWhile id ∧
      scan rest (fun _ => []) true w = (w.dropWhile id).tail := by
    induction w with
    | nil => simp [scan]
    | cons a w ih => cases a <;> simp [scan, step, rest, ih, he]
  exact ⟨(funext fun w => (hx w).1) ▸ polyScan step (fun _ => []) true,
    (funext fun w => (hx w).2) ▸ polyScan rest (fun _ => []) true⟩

private def pairBlock (e : List Bool) (n : ℕ) := delimit (delimit e ++ bitEncode n)

private def pathBlock (n : ℕ) (s : List Bool) (j : ℕ) :=
  let p := frameAt (bitEncode j) s
  pairBlock (firstFrame p) (n + j) ++ pairBlock (afterFrame p) (n + j)

private theorem pathBlock_eq (n : ℕ) (es : List Edge) :
    bitEncode (forks (es.mapIdx fun j e => (n + j, e))) =
      (List.range es.length).flatMap (pathBlock n (bitEncode es)) := by
  have hm : es.mapIdx (fun j e => (n + j, e)) =
      (List.range es.length).map (fun j => (n + j, es.getD j (0, 0))) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [List.length_mapIdx] at hj
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj]
  rw [DenseSAT.Converter.bitEncode_eq_flatMap, hm, forks, List.flatMap_map, List.flatMap_assoc,
    List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have he : frameAt (bitEncode j) (bitEncode es) =
      delimit (bitEncode es[j].1) ++ bitEncode es[j].2 := by
    have hu : undelimitBlocks (bitEncode es) = some (es.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    simp only [frameAt, hu, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    rfl
  simp only [pathBlock, he, firstFrame_delimit, afterFrame_delimit, List.getD_eq_getElem _ _ hj,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, pairBlock]
  rfl

private theorem path_poly {n : List Bool → ℕ} {es : List Bool → List Edge}
    (hn : PolyCount n) (he : IsPolyTime fun w => bitEncode (es w))
    (hlen : PolyCount fun w => (es w).length) :
    IsPolyTime fun w => bitEncode (forks ((es w).mapIdx fun j e => (n w + j, e))) := by
  simp only [pathBlock_eq]
  apply polyFlatMapRange hlen
  have hi := PolyCount.length polyFirstFrame
  have hframe := polyFrameAt hi.binary (polyAfterFrame.comp he)
  have hn' : PolyCount (fun w => n (afterFrame w)) := polyAfterFrame.comp hn
  have hmid := (hn'.add hi).binary
  have h₁ := polyPack (polyPack (hframe.comp polyFirstFrame) hmid) (polyConst [])
  have h₂ := polyPack (polyPack (hframe.comp polyAfterFrame) hmid) (polyConst [])
  simp only [List.append_nil] at h₁ h₂
  exact polyAppend h₁ h₂

private theorem terminal_poly {t : List Bool → ℕ} (ht : PolyCount t) :
    IsPolyTime fun w => bitEncode (List.range (t w)) := by
  simp only [DenseSAT.Converter.bitEncode_eq_flatMap]
  apply polyFlatMapRange (f := fun _ j => delimit (bitEncode j)) ht
  simpa only [List.append_nil] using
    polyPack (PolyCount.length polyFirstFrame).binary (polyConst [])

private theorem output_poly {b : List Bool → Board} (hb : Readable b) :
    IsPolyTime fun w => bitEncode (b w).output := by
  have hn := hb.area.mul (PolyCount.const 101)
  obtain ⟨he, hl⟩ := hb.edges
  have ht := terminal_poly (hb.area.mul (PolyCount.const 46))
  exact polyPack (hn.add hl).binary (polyPack (path_poly hn he hl) (polyPack ht hb.budget.binary))

/-- The map `emit` from input bits to the encoded cut instance runs in polynomial time. -/
theorem poly_emit : IsPolyTime emit := by
  let b := fun w : List Bool =>
    let r := (w.dropWhile id).tail
    Board.mk (r.takeWhile id).length (w.takeWhile id).length (r.dropWhile id).tail
  have hb : Readable b := ⟨PolyCount.length (header.2.comp header.1),
    PolyCount.length header.1, header.2.comp header.2⟩
  exact polyIte polyIsEmpty (polyConst (bitEncode trivialCut)) (output_poly hb)

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
