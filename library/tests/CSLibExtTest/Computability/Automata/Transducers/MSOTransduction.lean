/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.MSOTransduction

/-! # Tests for MSO-definable graph and string transductions

* Two edges of the edge representation of `[true, false]` that it has and two that it lacks, and a
  label and an edge of its node representation.
* The one-copy specification `copyOnce` relates the edge representation of every word over `Bool`
  to an isomorphic graph.
* With one parameter `X`, the node formula `x ∈ X` of `keepParam` holds for no copy under the
  valuation `X = ∅` and for every copy under `X = V`.
* No $\lambda$-restricted MSO-definable string transduction maps the empty word to `[true]`. -/

namespace Cslib.Automata.MSOTransduction.Tests

open Cslib.Logic.GraphMSO Formula

-- The edges of the edge representation of `[true, false]` spell the word.
example : (edgeGraph [true, false]).edge 0 true 1 := by
  rw [edgeGraph_edge]
  exact ⟨rfl, rfl⟩

example : (edgeGraph [true, false]).edge 1 false 2 := by
  rw [edgeGraph_edge]
  exact ⟨rfl, rfl⟩

example : ¬ (edgeGraph [true, false]).edge 0 false 1 := by
  rw [edgeGraph_edge]
  simp

example : ¬ (edgeGraph [true, false]).edge 1 false 0 := by
  rw [edgeGraph_edge]
  simp

-- The node representation of `[true, false]` labels its nodes by the letters.
example : (nodeGraph [true, false]).label 1 = false := by
  rw [nodeGraph_label]
  rfl

example : (nodeGraph [true, false]).edge 0 () 1 := by
  rw [nodeGraph_edge]
  rfl

/-- One copy of each node, always kept, and an edge with label `b` between the copies of `u` and
`v` when the input has an edge from `u` to `v` with label `b`. -/
private def copyOnce (A : Type) : MSOTransduction Unit A Unit A 0 where
  Copy := Unit
  domain := .imp .bot .bot
  node _ _ := .imp .bot .bot
  edge _ _ b := .edge b 0 1

-- `copyOnce` relates the edge representation of a word to an isomorphic graph.
example (w : List Bool) : (copyOnce Bool).Rel (edgeGraph w) (edgeGraph w) := by
  rw [MSOTransduction.rel_iff]
  refine ⟨Fin.elim0, by simp [copyOnce], ?_⟩
  have hnode (u : Fin (w.length + 1)) :
      ∃! a : Unit, ((copyOnce Bool).node () a).Realize (edgeGraph w) ![u] Fin.elim0 :=
    ⟨(), by simp [copyOnce], fun _ _ => rfl⟩
  rw [LabelledGraph.iso_iff]
  refine ⟨Equiv.ofBijective (fun p => p.1.1) ⟨fun p q h => ?_, fun u => ⟨⟨(u, ()), hnode u⟩, rfl⟩⟩,
    fun _ => rfl, fun p b q => ?_⟩
  · exact Subtype.ext (Prod.ext h rfl)
  · rw [MSOTransduction.image_edge]
    simp only [copyOnce, realize_edge, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Iff.rfl

/-- With one parameter `X`: the copy of a node is kept, with the label `()`, when the node is in
`X`; there are no edges. -/
private def keepParam (A : Type) : MSOTransduction Unit A Unit A 1 where
  Copy := Unit
  domain := .imp .bot .bot
  node _ _ := .mem 0 0
  edge _ _ _ := .bot

-- Under the valuation `X = ∅` no copy is kept.
example (w : List Bool) (p : Fin (w.length + 1) × Unit) :
    ¬ ∃! a : Unit, ((keepParam Bool).node p.2 a).Realize (edgeGraph w) ![p.1] ![∅] := by
  simp [keepParam]

-- Under the valuation `X = V` every copy is kept.
example (w : List Bool) (p : Fin (w.length + 1) × Unit) :
    ∃! a : Unit, ((keepParam Bool).node p.2 a).Realize (edgeGraph w) ![p.1] ![Set.univ] :=
  ⟨(), by simp [keepParam], fun _ _ => rfl⟩

-- A `λ`-restricted MSO-definable string transduction cannot map the empty word to `[true]`.
example {m : Set (List Bool × List Bool)} (hm : IsNodeMSOStringTransduction m)
    (h : ([], [true]) ∈ m) : False := by
  simpa using hm.eq_nil h

end Cslib.Automata.MSOTransduction.Tests
