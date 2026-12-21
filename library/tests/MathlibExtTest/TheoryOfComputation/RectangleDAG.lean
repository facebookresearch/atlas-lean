/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.TheoryOfComputation.RectangleDAG

/-!
# Rectangle-DAG representation tests

The examples below exercise
`MathlibExt.TheoryOfComputation.RectangleDAGWanted.rectangleDAG_model` on a five-vertex graph
with shared vertices, unary branching, overlapping child rectangles, and both Boolean outputs.
They also reject a graph violating each of the seven representation conditions.

## Main results

`MathlibExtTest.TheoryOfComputation.RectangleDAG.five_vertices_size` checks the node count
for the Boolean search relation used in the examples.
-/

public section

namespace MathlibExtTest.TheoryOfComputation.RectangleDAG

open MathlibExt.Computability.CommunicationComplexity
open MathlibExt.TheoryOfComputation.RectangleDAGWanted

private abbrev search : Set (Bool × Bool × Bool) := {t | t.2.2 = t.1}

private abbrev edges (v w : Fin 5) : Prop :=
  (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (v = 1 ∧ w = 3) ∨ (v = 2 ∧ (w = 3 ∨ w = 4))

private abbrev labels (v : Fin 5) : Rectangle Bool Bool :=
  ({x | ((v = 1 ∨ v = 3) → x = false) ∧ (v = 4 → x = true)}, Set.univ)

private abbrev sample : RectangleDAGData Bool Bool Bool (Fin 5) where
  graph := ⟨edges⟩
  root := 0
  rectangle := fun v => (labels v).points
  output := fun v _ => decide (v = 4)

private abbrev Represents (d : RectangleDAGData Bool Bool Bool (Fin 5)) : Prop :=
  ∃ D : RectangleDAG (Fin 5) Bool Bool Bool (fun x y o => (x, y, o) ∈ search),
    D.root = d.root ∧
    (∀ v w, w ∈ D.children v ↔ d.graph.Adj v w) ∧
    (∀ v, (D.label v).points = d.rectangle v) ∧
    (∀ v (hv : D.children v = ∅) (hv' : ¬ ∃ w, d.graph.Adj v w),
      D.output v hv = d.output v hv')

private abbrev Conditions (d : RectangleDAGData Bool Bool Bool (Fin 5)) : Prop :=
  (∀ v, ¬ Relation.TransGen d.graph.Adj v v) ∧
  (∀ v, ¬ d.graph.Adj v d.root) ∧
  (∀ v, Nat.card {w : Fin 5 // d.graph.Adj v w} ≤ 2) ∧
  (∀ v, ∃ R : Rectangle Bool Bool, d.rectangle v = R.points) ∧
  d.rectangle d.root = Set.univ ∧
  (∀ v, (∃ w, d.graph.Adj v w) → ∀ x y, (x, y) ∈ d.rectangle v →
    ∃ w, d.graph.Adj v w ∧ (x, y) ∈ d.rectangle w) ∧
  (∀ v (hv : ¬ ∃ w, d.graph.Adj v w), ∀ x y,
    (x, y) ∈ d.rectangle v → (x, y, d.output v hv) ∈ search)

private theorem model (d : RectangleDAGData Bool Bool Bool (Fin 5)) :
    Represents d ↔ Conditions d :=
  (rectangleDAG_model Bool Bool Bool (Fin 5) search (fun x _ => ⟨x, rfl⟩)).1 d

example : Represents sample := by
  apply (model sample).mpr
  refine ⟨?_, ?_, ?_, fun v => ⟨labels v, rfl⟩, ?_, ?_, ?_⟩
  · have hedge : ∀ v w, sample.graph.Adj v w → v.val < w.val := by decide
    have hpath (a b : Fin 5) (h : Relation.TransGen sample.graph.Adj a b) :
        a.val < b.val := by
      induction h with
      | single h => exact hedge _ _ h
      | tail _ h ih => exact Nat.lt_trans ih (hedge _ _ h)
    intro v h
    exact Nat.lt_irrefl v.val (hpath v v h)
  · decide
  · intro v
    rw [Nat.card_eq_fintype_card]
    fin_cases v <;> decide
  · ext p
    simp [Rectangle.points]
  · simp only [Rectangle.points, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    decide
  · intro v hv x y hxy
    have hleaf : v = 3 ∨ v = 4 :=
      (by decide : ∀ v : Fin 5, (¬ ∃ w, sample.graph.Adj v w) → v = 3 ∨ v = 4) v hv
    rcases hleaf with rfl | rfl <;> simp_all [Rectangle.points]

/-- `MathlibExtTest.TheoryOfComputation.RectangleDAG.five_vertices_size` counts each vertex
once even when it has several parents. -/
public theorem five_vertices_size
    (D : RectangleDAG (Fin 5) Bool Bool Bool (fun x _ o => o = x)) :
    D.size = 5 := by
  simpa using (rectangleDAG_model Bool Bool Bool (Fin 5) search
    (fun x _ => ⟨x, rfl⟩)).2 D

private abbrev cyclic : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with
    graph := ⟨fun v w => edges v w ∨ (v = 3 ∧ w = 3)⟩
    output := fun v _ => decide (v = 4) }

example : ¬ Represents cyclic := by
  intro h
  exact ((model cyclic).mp h).1 3 (Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩))

private abbrev incoming : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with
    graph := ⟨fun v w =>
      (v = 1 ∧ w = 0) ∨ (v = 0 ∧ w = 2) ∨ (v = 2 ∧ (w = 3 ∨ w = 4))⟩
    output := fun v _ => decide (v = 4) }

example : ¬ Represents incoming := by
  intro h
  exact ((model incoming).mp h).2.1 1 (Or.inl ⟨rfl, rfl⟩)

private abbrev branching : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with
    graph := ⟨fun v w => edges v w ∨ (v = 0 ∧ w = 4)⟩
    output := fun v _ => decide (v = 4) }

example : ¬ Represents branching := by
  intro h
  have hc := ((model branching).mp h).2.2.1 0
  have hthree : Nat.card {w : Fin 5 // branching.graph.Adj 0 w} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hthree] at hc
  exact (by decide : ¬ (3 ≤ 2)) hc

private abbrev nonrectangular : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with
    graph := ⟨fun v w => edges v w ∨ (v = 1 ∧ w = 4)⟩
    rectangle := fun v => if v = 1 then {p | p.1 = p.2} else sample.rectangle v
    output := fun v _ => decide (v = 4) }

example : ¬ Represents nonrectangular := by
  intro h
  obtain ⟨R, hR⟩ := ((model nonrectangular).mp h).2.2.2.1 1
  have hff : false ∈ R.1 ∧ false ∈ R.2 := by
    change (false, false) ∈ R.points
    rw [← hR]
    simp
  have htt : true ∈ R.1 ∧ true ∈ R.2 := by
    change (true, true) ∈ R.points
    rw [← hR]
    simp
  have hft : (false, true) ∈ nonrectangular.rectangle 1 := hR.symm ▸ ⟨hff.1, htt.2⟩
  change false = true at hft
  exact Bool.noConfusion hft

private abbrev restrictedRoot : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with rectangle := fun v => if v = 0 then (labels 1).points else sample.rectangle v }

example : ¬ Represents restrictedRoot := by
  intro h
  have hfull := ((model restrictedRoot).mp h).2.2.2.2.1
  have hmem : (true, false) ∈ restrictedRoot.rectangle restrictedRoot.root :=
    hfull.symm ▸ Set.mem_univ _
  exact (by simp [Rectangle.points] :
    (true, false) ∉ restrictedRoot.rectangle restrictedRoot.root) hmem

private abbrev uncovered : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with rectangle := fun v => if v = 4 then ∅ else sample.rectangle v }

example : ¬ Represents uncovered := by
  intro h
  have hcover := ((model uncovered).mp h).2.2.2.2.2.1
  have hchild := hcover 2 ⟨3, by decide⟩ true false (by simp [Rectangle.points])
  obtain ⟨w, hw, hp⟩ := hchild
  fin_cases w <;> simp_all [Rectangle.points, edges]

private abbrev invalidOutput : RectangleDAGData Bool Bool Bool (Fin 5) :=
  { sample with output := fun _ _ => false }

example : ¬ Represents invalidOutput := by
  intro h
  have hsink := ((model invalidOutput).mp h).2.2.2.2.2.2
  have hvalid := hsink 4 (by decide) true false (by simp [Rectangle.points])
  change false = true at hvalid
  exact Bool.noConfusion hvalid

end MathlibExtTest.TheoryOfComputation.RectangleDAG
