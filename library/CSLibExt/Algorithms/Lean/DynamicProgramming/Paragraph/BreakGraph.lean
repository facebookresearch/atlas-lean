/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.Lines
public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.DAG.Correctness
import Mathlib.Data.List.FinRange

/-!
# Build the legal-break DAG from literal words

A vertex is an absolute boundary before or after a word. A directed edge starts at `i`,
ends at `j>i`, and charges exactly one nonempty line of the original paragraph. Each
outgoing row updates occupied width while scanning right; no substring is remeasured
from its beginning at every candidate end. A forced break stops the row.
-/

public section
namespace Cslib.Algorithms.Lean.Paragraph
open BellmanFord
variable {α : Type*}

private def one (j : ℕ) : Option ℤ → List (ℕ × ℤ)
  | none => [] | some v => [(j,v)]

private theorem one_iff (j i : ℕ) (c : Option ℤ) (v : ℤ) : (j,v) ∈ one i c ↔ j=i ∧ c=some v := by
  cases c <;> simp [one,eq_comm]

/-- **Scan possible ends of one line.** The next unexamined word is at absolute position
`s`. `used` counts earlier words and their internal gaps. Emit each feasible end offset
with its integer charge, and stop extending at the first mandatory boundary.

Source: incremental row construction given here for the fixed-width model. -/
def row (r : Style) (s used : ℕ) : List (Word α) → List (ℕ × ℤ)
  | [] => []
  | a::xs => one (s+1) (finish r xs.isEmpty a (used+a.width)) ++
      if a.stop = .force then [] else row r (s+1) (used+a.width+a.gap) xs

private theorem extendLine (r : Style) (last : Bool) (b : ℕ) (a : Word α) (l : List (Word α))
    (ne : l ≠ []) : lineCost r last b (a::l) =
    if a.stop = .force then none else lineCost r last (b+a.width+a.gap) l := by
  cases l with | nil => contradiction | cons => rfl

/-- **Exact row membership in terms of original list factorizations.** A reported edge
exists with a given price exactly when the scanned suffix begins with that actual line,
its end offset is correct, and its literal line charge is that price. The final-line rule
is used exactly when no words remain.

Source: correctness of the row construction proved here. -/
theorem row_iff (r : Style) (s used : ℕ) (xs : List (Word α)) (j : ℕ) (v : ℤ) :
    (j,v) ∈ row r s used xs ↔ ∃ l tail, xs = l ++ tail ∧ j = s + l.length ∧
      lineCost r tail.isEmpty used l = some v := by
  induction xs generalizing s used with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨l,tail,eq,_,ok⟩; cases l <;> simp_all [lineCost]
  | cons a xs ih =>
    rw [row,List.mem_append,one_iff]; constructor
    · rintro (⟨jEq,ok⟩ | later)
      · exact ⟨[a],xs,rfl,jEq,ok⟩
      · by_cases must : a.stop = .force
        · simp [must] at later
        · rw [ite_eq_right must] at later
          obtain ⟨l,t,split,idx,price⟩ := (ih ..).mp later
          have nonempty : l ≠ [] := by rintro rfl; cases price
          refine ⟨a::l,t,by simp [split],by simp; omega,?_⟩
          rw [extendLine _ _ _ _ _ nonempty,ite_eq_right must]; exact price
    · rintro ⟨l,tail,split,idx,price⟩; cases l with
      | nil => cases price
      | cons b l =>
        obtain ⟨rfl,rest⟩ := List.cons.inj split
        cases l with
        | nil => left; simpa [rest,lineCost] using And.intro idx price
        | cons c ls =>
          right; rw [extendLine _ _ _ _ (c::ls) (List.cons_ne_nil _ _)] at price
          split at price
          next => contradiction
          next no =>
            rw [ite_eq_right no]; apply (ih ..).mpr
            exact ⟨c::ls,tail,rest,by simp at idx ⊢; omega,price⟩

private def edgeFrom {n : ℕ} (s : Fin (n + 1)) (p : ℕ × ℤ) : Option (Edge (n+1)) :=
  if h : p.1 < n+1 then some ⟨s,⟨p.1,h⟩,p.2⟩ else none

/-- **Legal directed, signed-weighted break edges.** The `n+1` vertices are the original
word boundaries, including 0 and `n`. This is a real edge list for the library's integer
DAG shortest-path routine, not a graph defined using the optimizer's answer.

Source: paragraph-to-DAG construction given here; edge type `BellmanFord.Edge`. -/
def edges (r : Style) (xs : List (Word α)) : List (Edge (xs.length + 1)) :=
  (List.finRange (xs.length + 1)).flatMap fun i =>
    (row r i.val 0 (xs.drop i.val)).filterMap (edgeFrom i)

/-- **Exactly one feasible literal line per legal edge occurrence and weight.** Reading
from an original edge's source splits the remaining words into that line and the exact
suffix on which later lines must be formed.

Source: edge interpretation proved here for the paragraph graph. -/
theorem edge_iff (r : Style) (xs : List (Word α)) (e : Edge (xs.length + 1)) :
    e ∈ edges r xs ↔ ∃ l tail, xs.drop e.source.val = l ++ tail ∧
      e.target.val = e.source.val+l.length ∧ lineCost r tail.isEmpty 0 l = some e.weight := by
  constructor
  · intro m; obtain ⟨s,_,rs⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨j,v⟩,q,eq⟩ := List.mem_filterMap.mp rs; unfold edgeFrom at eq; split at eq
    next yes => cases eq; exact (row_iff ..).mp q
    next => contradiction
  · intro h; have m := (row_iff ..).mpr h
    apply List.mem_flatMap.mpr
    refine ⟨e.source,List.mem_finRange _,List.mem_filterMap.mpr ⟨_,m,?_⟩⟩
    simp [edgeFrom,e.target.isLt]

/-- **Original boundary order is a complete topological order.** Strict progress is by
word count, not measured width: zero-width occurrences remain distinct vertices, and
negative line scores cannot introduce a cycle.

Source: topological-order certificate proved here for `DAGShortestPaths.run`. -/
theorem order_valid (r : Style) (xs : List (Word α)) :
    TopologicalSort.IsTopologicalOrder (toDirectedAdjacency (edges r xs))
      (List.finRange (xs.length + 1)) := by
  refine ⟨List.nodup_finRange _,fun _ => Iff.rfl,?_⟩; intro i j h
  obtain ⟨e,m,rfl,rfl⟩ := edge_toDirectedAdjacency_iff.mp h
  obtain ⟨l,_,_,eq,price⟩ := (edge_iff ..).mp m
  have ne : l ≠ [] := by rintro rfl; cases price
  simp only [List.idxOf_finRange]; have := List.length_pos_iff.mpr ne; omega

end Cslib.Algorithms.Lean.Paragraph
