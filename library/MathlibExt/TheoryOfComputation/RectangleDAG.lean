/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

/-!
# Rectangle-DAG representation

`MathlibExt.TheoryOfComputation.RectangleDAGWanted.RectangleDAGData` specifies a labelled
directed graph.

## Main results

`MathlibExt.TheoryOfComputation.RectangleDAGWanted.rectangleDAG_model` characterizes its
representation by a rectangle-DAG through acyclicity, a root with no incoming edges,
out-degree at most two, rectangular labels, a full root label, coverage at non-sinks,
and valid sink outputs. The size counts each vertex once.

## References

A. A. Razborov, "Unprovability of lower bounds on circuit size in certain fragments of
bounded arithmetic", Izvestiya Mathematics 59 (1995), 205–227; D. Sokolov, "Dag-like communication
and its applications", CSR (2017); P. Pudlák, "On extracting computations from propositional
proofs", FSTTCS (2010); A. Garg, M. Göös, P. Kamath and D. Sokolov, "Monotone circuit lower bounds
from resolution", STOC (2018), Theory of Computing 16 (2020), §§2.1–2.2.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.TheoryOfComputation.RectangleDAGWanted

open MathlibExt.Computability.CommunicationComplexity

universe uX uY uO uV

/-- A directed graph with a distinguished root, input-set labels, and output labels at sinks. -/
structure RectangleDAGData (X : Type uX) (Y : Type uY) (O : Type uO) (V : Type uV) where
  graph : Digraph V
  root : V
  rectangle : V → Set (X × Y)
  output : (v : V) → (¬ ∃ w, graph.Adj v w) → O

/-- **Rectangle-DAGs for a total two-party search problem.** A labelled directed graph is
represented by `RectangleDAG` exactly when it is acyclic, its root has no incoming edges,
its out-degree is at most two, every vertex label is a combinatorial rectangle, its root
label is the full input product, every non-sink rectangle is covered by its children's
rectangles, and every sink output is valid throughout its rectangle. The representation
preserves the vertices, root, edges, rectangle points, and sink outputs.

The vertex type is finite, as in the cited sources. Its size is the natural-number node count
`Fintype.card V`, counting a shared vertex once. The input and output types need not be finite.
Unary nodes are allowed, and the covering rectangles may overlap. The root condition follows the
rooted-DAG convention in Garg–Göös–Kamath–Sokolov, §§2.1–2.2.

Sources: A. A. Razborov, "Unprovability of lower bounds on circuit size in certain fragments of
bounded arithmetic", Izvestiya Mathematics 59 (1995), 205–227; D. Sokolov, "Dag-like communication
and its applications", CSR (2017); P. Pudlák, "On extracting computations from propositional
proofs", FSTTCS (2010); A. Garg, M. Göös, P. Kamath and D. Sokolov, "Monotone circuit lower bounds
from resolution", STOC (2018), Theory of Computing 16 (2020), §§2.1–2.2. -/
public theorem rectangleDAG_model (X : Type uX) (Y : Type uY) (O : Type uO) (V : Type uV)
    [Fintype V] (S : Set (X × Y × O)) (hTotal : ∀ x y, ∃ o, (x, y, o) ∈ S) :
    (∀ d : RectangleDAGData X Y O V,
      (∃ D : RectangleDAG V X Y O (fun x y o => (x, y, o) ∈ S),
        D.root = d.root ∧
        (∀ v w, w ∈ D.children v ↔ d.graph.Adj v w) ∧
        (∀ v, (D.label v).points = d.rectangle v) ∧
        (∀ v (hv : D.children v = ∅) (hv' : ¬ ∃ w, d.graph.Adj v w),
          D.output v hv = d.output v hv')) ↔
      (∀ v, ¬ Relation.TransGen d.graph.Adj v v) ∧
      (∀ v, ¬ d.graph.Adj v d.root) ∧
      (∀ v, Nat.card { w : V // d.graph.Adj v w } ≤ 2) ∧
      (∀ v, ∃ R : Rectangle X Y, d.rectangle v = R.points) ∧
      d.rectangle d.root = Set.univ ∧
      (∀ v, (∃ w, d.graph.Adj v w) →
        ∀ x y, (x, y) ∈ d.rectangle v →
          ∃ w, d.graph.Adj v w ∧ (x, y) ∈ d.rectangle w) ∧
      (∀ v (hv : ¬ ∃ w, d.graph.Adj v w), ∀ x y,
        (x, y) ∈ d.rectangle v → (x, y, d.output v hv) ∈ S)) ∧
    (∀ D : RectangleDAG V X Y O (fun x y o => (x, y, o) ∈ S),
      D.size = Fintype.card V)
    := by
  classical
  -- The source's totality hypothesis `hTotal` is retained, although the seven conditions
  -- and every `RectangleDAG` already make `S` total.
  have _ := hTotal
  refine ⟨?_, fun _ => rfl⟩
  intro d
  constructor
  · rintro ⟨D, hroot, hedge, hlabel, houtput⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hcycle
      have hcycle' : Relation.TransGen (fun u v => u ∈ D.children v) v v :=
        Relation.TransGen.mono (fun a b h => (hedge b a).mpr h)
          v v (Relation.TransGen.swap v v hcycle)
      exact D.wf.transGen.irrefl.irrefl v hcycle'
    · intro v h
      exact D.root_noIncoming v (hroot.symm ▸ (hedge v d.root).mpr h)
    · intro v
      rw [Nat.subtype_card (D.children v) (hedge v)]
      exact D.children_card_le v
    · intro v
      exact ⟨D.label v, (hlabel v).symm⟩
    · rw [← hroot, ← hlabel]
      exact D.root_full
    · intro v hv x y hxy
      obtain ⟨w, hw⟩ := hv
      obtain ⟨u, hu, hxy'⟩ := D.cover v ⟨w, (hedge v w).mpr hw⟩
        ((hlabel v).symm ▸ hxy)
      exact ⟨u, (hedge v u).mp hu, hlabel u ▸ hxy'⟩
    · intro v hv x y hxy
      have hempty : D.children v = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro w hw
        exact hv ⟨w, (hedge v w).mp hw⟩
      rw [← houtput v hempty hv]
      exact D.output_valid v hempty ((hlabel v).symm ▸ hxy)
  · rintro ⟨hacyclic, hroot, hcard, hrectangle, hfull, hcover, houtput⟩
    let children (v : V) : Finset V := Finset.univ.filter (d.graph.Adj v)
    have hedge (v w : V) : w ∈ children v ↔ d.graph.Adj v w := by
      simp [children]
    choose label hlabel using hrectangle
    let _ : IsTrans V (fun u v => Relation.TransGen d.graph.Adj v u) :=
      ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
    let _ : Std.Irrefl (fun u v => Relation.TransGen d.graph.Adj v u) := ⟨hacyclic⟩
    have hwf : WellFounded (fun u v => u ∈ children v) :=
      (Finite.wellFounded_of_trans_of_irrefl
        (fun u v => Relation.TransGen d.graph.Adj v u)).mono
          (fun u v h => Relation.TransGen.single ((hedge v u).mp h))
    have hsink (v : V) (hv : children v = ∅) : ¬ ∃ w, d.graph.Adj v w := by
      rintro ⟨w, hw⟩
      exact Finset.notMem_empty w (hv ▸ (hedge v w).mpr hw)
    let D : RectangleDAG V X Y O (fun x y o => (x, y, o) ∈ S) :=
      { root := d.root
        children := children
        wf := hwf
        root_noIncoming := fun v h => hroot v ((hedge v d.root).mp h)
        children_card_le := fun v => (Nat.subtype_card (children v) (hedge v)) ▸ hcard v
        label := label
        root_full := (hlabel d.root).symm.trans hfull
        cover := by
          intro v hv p hp
          obtain ⟨w, hw⟩ := hv
          obtain ⟨u, hu, hp'⟩ := hcover v ⟨w, (hedge v w).mp hw⟩ p.1 p.2
            ((hlabel v).symm ▸ hp)
          exact ⟨u, (hedge v u).mpr hu, hlabel u ▸ hp'⟩
        output := fun v hv => d.output v (hsink v hv)
        output_valid := by
          intro v hv x y hxy
          exact houtput v (hsink v hv) x y ((hlabel v).symm ▸ hxy) }
    exact ⟨D, rfl, hedge, fun v => (hlabel v).symm, fun _ _ _ => rfl⟩

end MathlibExt.TheoryOfComputation.RectangleDAGWanted
