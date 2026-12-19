/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Preorder.Finite

/-! # Terminal strongly connected components of a digraph

Reachability includes the zero-length path. Minimizing forward-reachable sets under inclusion
finds a reachable terminal component without constructing a condensation graph.
-/

@[expose] public section

namespace Digraph

open Relation

/-- A set `C` of vertices of a digraph `G` is a terminal strongly connected component if it is
one entire class of mutual reachability by paths of length at least zero and no edge leaves it.
In particular an empty set is never a component, and an isolated vertex forms one.

Sources:
A. Garg et al., *Synchronous versus asynchronous modeling of gene regulatory networks*,
Definitions 3–5, https://doi.org/10.1093/bioinformatics/btn336 (reachability and attractors). -/
def IsTerminalComponent {V : Type*} (G : Digraph V) (C : Set V) : Prop :=
  (∃ v, C = {w | AntisymmRel (ReflTransGen G.Adj) v w}) ∧
    ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C

/-- A set `C` in any digraph `G` is a terminal strongly connected component exactly when `C` is
nonempty and every vertex in `C` reaches precisely `C`, allowing paths of length zero.

Sources:
A. Garg et al., *Synchronous versus asynchronous modeling of gene regulatory networks*,
Definitions 3–5, https://doi.org/10.1093/bioinformatics/btn336; equivalence derived here. -/
theorem isTerminalComponent_iff {V : Type*} (G : Digraph V) (C : Set V) :
    G.IsTerminalComponent C ↔ C.Nonempty ∧ ∀ v ∈ C, {w | ReflTransGen G.Adj v w} = C := by
  constructor
  · rintro ⟨⟨a, rfl⟩, closed⟩
    refine ⟨⟨a, .refl, .refl⟩, fun v hv => Set.ext fun w => ⟨?_, ?_⟩⟩
    · intro h
      change ReflTransGen G.Adj v w at h
      induction h with
      | refl => exact hv
      | tail _ e ih => exact closed _ ih _ e
    · intro hw
      exact hv.2.trans hw.1
  · rintro ⟨⟨a, ha⟩, reach⟩
    have mem {v w : V} (hv : v ∈ C) : w ∈ C ↔ ReflTransGen G.Adj v w := by
      change w ∈ C ↔ w ∈ {z | ReflTransGen G.Adj v z}
      rw [reach v hv]
    refine ⟨⟨a, Set.ext fun w => ⟨fun hw => ⟨(mem ha).1 hw, (mem hw).1 ha⟩,
      fun hw => (mem ha).2 hw.1⟩⟩, ?_⟩
    exact fun v hv w e => (mem hv).2 (.single e)

/-- In any finite digraph `G`, each starting vertex `x` reaches a vertex of a terminal strongly
connected component by a finite, possibly zero-length path. This is an existence statement about
a path, not a claim that every path eventually enters a terminal component.

Sources:
A. Garg et al., *Synchronous versus asynchronous modeling of gene regulatory networks*,
Definitions 3–5, https://doi.org/10.1093/bioinformatics/btn336; finite-graph result derived here. -/
theorem exists_reachable_terminalComponent {V : Type*} [Finite V] (G : Digraph V) (x : V) :
    ∃ C, G.IsTerminalComponent C ∧ ∃ v ∈ C, ReflTransGen G.Adj x v := by
  let R (v : V) : Set V := {w | ReflTransGen G.Adj v w}
  have sub {v w : V} (h : w ∈ R v) : R w ⊆ R v := fun _ hk => h.trans hk
  obtain ⟨v, hmin⟩ := Set.Finite.exists_minimalFor R (R x) (Set.toFinite _) ⟨x, .refl⟩
  refine ⟨R v, (isTerminalComponent_iff G _).2 ⟨⟨v, .refl⟩, fun w hw => ?_⟩,
    v, .refl, hmin.1⟩
  exact Set.Subset.antisymm (sub hw) (hmin.le_of_le (sub hmin.1 hw) (sub hw))

end Digraph
