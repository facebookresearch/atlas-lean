/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Size

/-!
# Reading the two endpoints of a Karp pair

Enumerate the pairs in their original order, with the second vertex decreasing.
Write one framed unary coordinate per pair and read the frame at the slot index.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open MetaMathlibExt BitstringEncoding Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop

variable {X : Type} {c : X → Word} {n : X → ℕ} {e : ∀ x, Slot (n x)}

/-- A loop over the first `n` natural numbers, in increasing order. -/
theorem range (hn : Counts c n) (f : X → ℕ → Word)
    (hf : Writes (push c n) (fun u => f u.1 u.2.val)) :
    Writes c (fun x => (List.range (n x)).flatMap (f x)) := by
  apply (loop hn (fun x i => f x i.val) hf).congr
  intro x
  have eq : List.range (n x) = (List.finRange (n x)).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_range,List.getElem_map,List.getElem_finRange]
    rfl
  rw [eq,List.flatMap_map]

/-- Skipping an iteration is equivalent to filtering before concatenation. -/
theorem skip {α : Type} (l : List α) (p : α → Bool) (f : α → Word) :
    (l.filter p).flatMap f = l.flatMap (fun a => if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

private def field (b : Bool) (p : ℕ × ℕ) := List.replicate (if b then p.2 else p.1) false

private theorem table (hn : Counts c n) (b : Bool) :
    Writes c (fun x => ((pairs (n x)).map (field b) |>.map delimit).flatten) := by
  have rev (k : ℕ) : (List.range k).reverse = (List.range k).map (fun j => k - 1 - j) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_reverse,List.getElem_map,List.getElem_range,List.getElem_range,
      List.length_range]
  simp only [← List.flatMap_def,List.flatMap_map,pairs,List.flatMap_assoc,skip,rev,
    decide_eq_true_eq]
  apply range hn
  have hn' := hn.up n
  apply range hn'
  have i := (index c n).up (fun u => n u.1)
  have j := ((hn'.up (fun u => n u.1)).sub (num _ 1)).sub (index _ _)
  apply (i.lt j).word _ (const _ [])
  cases b
  · exact i.unary.map StreamScan.polyDelimit
  · exact j.unary.map StreamScan.polyDelimit

private theorem endpoint (hn : Counts c n) (he : Counts c (fun x => (e x).val)) (b : Bool) :
    Counts c (fun x => if b then (e x).hi.val else (e x).lo.val) := by
  obtain ⟨F,hF,hf⟩ := he.binary
  obtain ⟨T,hT,ht⟩ := table hn b
  refine ⟨_,PolyCount.length (polyFrameAt hF hT),?_⟩
  intro x
  have hl : (e x).val < ((pairs (n x)).map (field b)).length := by
    rw [List.length_map]; exact (e x).isLt
  simp only [hf,ht,frameAt,undelimitBlocks_flatten_delimit,PolyRaw.encode_nat,decode_encodeNat]
  rw [List.getD_eq_getElem _ _ hl,List.getElem_map]
  exact List.length_replicate

/-- Read the smaller endpoint of an available pair index by `polyFrameAt`. -/
theorem lo (hn : Counts c n) (he : Counts c (fun x => (e x).val)) :
    Counts c (fun x => (e x).lo.val) := endpoint hn he false

/-- Read the larger endpoint of an available pair index by `polyFrameAt`. -/
theorem hi (hn : Counts c n) (he : Counts c (fun x => (e x).val)) :
    Counts c (fun x => (e x).hi.val) := endpoint hn he true

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
