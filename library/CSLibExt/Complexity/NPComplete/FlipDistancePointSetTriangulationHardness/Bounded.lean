/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Counts
public import Mathlib.Data.List.FinRange

/-!
# Loops over dependent finite ranges

Prefix the old input by a framed unary index. The polynomial witness for the body is
allowed to do anything on an out-of-range index: the loop never calls it there.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

variable {X : Type} {c : X → Word} {n : X → ℕ}

/-- Input to a loop with `n x` iterations, with the current index in the first frame. -/
def push (c : X → Word) (n : X → ℕ) (u : Σ x, Fin (n x)) :=
  delimit (List.replicate u.2.val false) ++ c u.1

/-- Projection to the previous frame, by `polyAfterFrame`. -/
theorem outer (c : X → Word) (n : X → ℕ) : Writes (push c n) (fun u => c u.1) :=
  ⟨_,polyAfterFrame,fun _ => afterFrame_delimit _ _⟩

/-- Read the current loop index by `polyFirstFrame` and `PolyCount.length`. -/
theorem index (c : X → Word) (n : X → ℕ) : Counts (push c n) (fun u => u.2.val) :=
  ⟨_,PolyCount.length polyFirstFrame,fun _ => by
    simp only [push,firstFrame_delimit,List.length_replicate]⟩

/-- Concatenate the outputs in index order, by `polyFlatMapRange`. -/
theorem loop (hn : Counts c n) (f : ∀ x, Fin (n x) → Word)
    (hf : Writes (push c n) (fun u => f u.1 u.2)) :
    Writes c (fun x => (List.finRange (n x)).flatMap (f x)) := by
  obtain ⟨N,hN,en⟩ := hn
  obtain ⟨F,hF,ef⟩ := hf
  let out (w : Word) (i : ℕ) := F (delimit (List.replicate i false) ++ w)
  have hp := (polyPack (PolyCount.length polyFirstFrame) polyAfterFrame).comp hF
  refine ⟨_,polyFlatMapRange (f := out) hN hp,fun x => ?_⟩
  have eq : List.range (n x) = (List.finRange (n x)).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_range,List.getElem_map,List.getElem_finRange]
    rfl
  rw [en,eq,List.flatMap_map]
  exact List.flatMap_congr fun i _ => ef ⟨x,i⟩

/-- A bounded existential test using one output bit for each successful iteration. -/
theorem anyFin (hn : Counts c n) (p : ∀ x, Fin (n x) → Prop)
    (hp : Checks (push c n) (fun u => p u.1 u.2)) :
    Checks c (fun x => ∃ i, p x i) := by
  classical
  have h := loop hn (fun x i => if p x i then [true] else [])
    (hp.word (const _ [true]) (const _ []))
  apply (h.test polyIsEmpty).neg.congr
  intro x
  simp [List.flatMap_eq_nil_iff]

/-- A bounded universal test by negating a bounded existential. -/
theorem allFin (hn : Counts c n) (p : ∀ x, Fin (n x) → Prop)
    (hp : Checks (push c n) (fun u => p u.1 u.2)) :
    Checks c (fun x => ∀ i, p x i) :=
  (anyFin hn (fun x i => ¬ p x i) hp.neg).neg.congr fun _ => by simp

/-- If a loop tests equality with one specified index, print a word computed at that
index using `loop` and the absence of repetitions in `List.finRange`. -/
theorem select (hn : Counts c n) (i : ∀ x, Fin (n x))
    (hi : Checks (push c n) (fun u => u.2 = i u.1)) (f : ∀ x, Fin (n x) → Word)
    (hf : Writes (push c n) (fun u => f u.1 u.2)) : Writes c (fun x => f x (i x)) := by
  apply (loop hn (fun x j => if j = i x then f x j else []) (hi.word hf (const _ []))).congr
  intro x
  let g (j : Fin (n x)) := if j = i x then f x j else []
  have aux (l : List (Fin (n x))) (hd : l.Nodup) (hm : i x ∈ l) : l.flatMap g = f x (i x) := by
    induction l with
    | nil => contradiction
    | cons j l ih =>
      obtain ⟨hj,hl⟩ := List.nodup_cons.mp hd
      rw [List.flatMap_cons]
      by_cases he : j = i x
      · subst j
        have hz : l.flatMap g = [] := List.flatMap_eq_nil_iff.mpr fun j h =>
          ite_eq_right (by rintro rfl; exact hj h)
        simp [g,hz]
      · rw [ih hl ((List.mem_cons.mp hm).resolve_left (Ne.symm he))]
        simp [g,he]
  exact aux _ (List.nodup_finRange _) (List.mem_finRange _)

/-- Recover a bounded counter from a polynomial test of equality to each possible value. -/
theorem recover (hn : Counts c n) (i : ∀ x, Fin (n x))
    (hi : Checks (push c n) (fun u => u.2 = i u.1)) : Counts c (fun x => (i x).val) :=
  (select hn i hi (fun _ j => List.replicate j.val false) (index c n).unary).length.congr
    fun _ => List.length_replicate

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
