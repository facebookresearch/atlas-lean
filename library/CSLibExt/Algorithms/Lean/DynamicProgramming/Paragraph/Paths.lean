/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.BreakGraph

/-!
# Cost-preserving correspondence between break paths and literal paragraph layouts

Read the target of each edge as an end offset. Every source-to-end path gives one literal
partition of the supplied words; every legally scored partition gives a path with the same
end offsets and signed weight. Thus the shortest-path theorem is about actual layouts,
not just walks in a model with no interpretation.
-/

public section
namespace Cslib.Algorithms.Lean.Paragraph
open BellmanFord
variable {α : Type*}

private theorem empty_flag {r : Style} {ls : List (List (Word α))} {v} (h : assess r ls = some v) :
    ls.flatten.isEmpty = ls.isEmpty := by
  cases ls with
  | nil => rfl
  | cons l ls =>
    have ne := nonempty_lines h l (.head _); cases l with
    | nil => contradiction
    | cons => rfl

private theorem rest_eq {xs : List (Word α)} {s j : ℕ} {l tail : List (Word α)}
    (h : xs.drop s = l ++ tail) (idx : j = s + l.length) : xs.drop j = tail := by
  rw [idx,← List.drop_drop,h,List.drop_left]

/-- **Decode an existing legal weighted path into its actual lines.** These lines
concatenate to the precise original suffix at its start, their ends are the visited
targets in order, and their price is the library's integer path weight.

Source: layout interpretation proved here using `BellmanFord.IsWeightedPath`. -/
theorem layout_of_path (r : Style) (xs : List (Word α)) {s : Fin (xs.length + 1)} {path}
    (h : IsWeightedPath (edges r xs) s (Fin.last xs.length) path) :
    ∃ ls, ls.flatten = xs.drop s.val ∧ List.factorEnds s.val ls = path.map (fun e => e.target.val) ∧
      assess r ls = some (pathWeight path) := by
  induction path generalizing s with
  | nil =>
    have eq : s = Fin.last xs.length := h.2.2
    exact ⟨[],by simp [eq],rfl,rfl⟩
  | cons e es ih =>
    have esrc : e.source = s := h.2.2.1
    obtain ⟨l,tail,split,idx,price⟩ := (edge_iff r xs e).mp (h.1 e (.head _))
    obtain ⟨ls,flat,ends,cost⟩ := ih (BellmanFord.isWeightedPath_tail h)
    have tailEq := flat.trans (rest_eq split idx); have flag := empty_flag cost
    rw [tailEq] at flag; rw [flag] at price; subst s
    refine ⟨l::ls,by simp [tailEq,split],?_,?_⟩
    · simp [List.factorEnds,← idx,ends]
    · simp [assess,price,cost,pathWeight]

/-- **Encode every legal literal layout as an original break-DAG path.** The entire
sequence of original end offsets and its total charge are preserved, even if the optimal
layout is tied or some legal internal breaks have negative price.

Source: converse reduction proved here for the stipulated line model. -/
theorem path_of_layout (r : Style) (xs : List (Word α)) (ls : List (List (Word α)))
    (s : Fin (xs.length + 1)) (flat : ls.flatten = xs.drop s.val) {v : ℤ}
    (cost : assess r ls = some v) :
    ∃ path, IsWeightedPath (edges r xs) s (Fin.last xs.length) path ∧ pathWeight path = v ∧
      path.map (fun e => e.target.val) = List.factorEnds s.val ls := by
  induction ls generalizing s v with
  | nil =>
    have hi := s.isLt; have len := congrArg List.length flat
    simp only [List.flatten_nil,List.length_nil,List.length_drop] at len
    have fin : s = Fin.last xs.length := Fin.ext (by change s.val = xs.length; omega)
    refine ⟨[],by simp [IsWeightedPath,fin],?_,rfl⟩; exact Option.some.inj cost
  | cons l ls ih =>
    cases price : lineCost r ls.isEmpty 0 l with
    | none => simp [assess,price] at cost
    | some a =>
      cases tailCost : assess r ls with
      | none => simp [assess,price,tailCost] at cost
      | some b =>
        have val : a+b = v := by simpa [assess,price,tailCost] using cost
        have split : xs.drop s.val = l ++ ls.flatten := flat.symm
        have len := congrArg List.length split
        simp only [List.length_drop,List.length_append] at len
        have hi := s.isLt
        let j : Fin (xs.length + 1) := ⟨s.val+l.length,by omega⟩
        let e : Edge (xs.length + 1) := ⟨s,j,a⟩
        have m : e ∈ edges r xs :=
          (edge_iff ..).mpr ⟨l,ls.flatten,split,rfl,by rwa [empty_flag tailCost]⟩
        obtain ⟨es,legal,bill,ends⟩ := ih j (rest_eq split (show j.val = _ from rfl)).symm tailCost
        have chain : IsWeightedPath (edges r xs) s (Fin.last xs.length) (e::es) := by
          cases es <;> simp_all [IsWeightedPath,e]
        refine ⟨e::es,chain,?_,?_⟩
        · change a + pathWeight es = v; rw [bill,val]
        · change j.val :: es.map _ = j.val :: List.factorEnds j.val ls; rw [ends]

/-- **Cost-preserving original-offset characterization for the full paragraph.** A given
cut list realizes a total exactly when the library graph has a source-to-final path of that
weight with those targets. No auxiliary empty line or final self-edge is inserted.

Source: exact reduction proved here by the two path/partition conversions. -/
theorem layout_iff_path (r : Style) (xs : List (Word α)) (cuts : List ℕ) (v : ℤ) :
    Layout r xs cuts v ↔ ∃ p, IsWeightedPath (edges r xs) 0 (Fin.last xs.length) p ∧
      pathWeight p = v ∧ p.map (fun e => e.target.val) = cuts := by
  constructor
  · rintro ⟨ls,flat,rfl,ok⟩; exact path_of_layout r xs ls 0 (by simpa using flat) ok
  · rintro ⟨p,h,rfl,rfl⟩; obtain ⟨ls,flat,ends,ok⟩ := layout_of_path r xs h
    exact ⟨ls,by simpa using flat,ends,ok⟩

end Cslib.Algorithms.Lean.Paragraph
