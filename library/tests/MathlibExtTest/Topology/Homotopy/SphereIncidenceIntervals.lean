/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SphereIncidenceIntervals

open PointGluedSpheres Topology Metric Set Function

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "I" => unitInterval

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] (A : Family n X)

example : Finite A.Junction := inferInstance
example (i : Fin n) (p : A.Junction) : A.graph.Adj (.inl i) (.inr p) ↔
    p.val ∈ range (A.sheet i) := A.incident i p
example (p : A.Junction) : 2 ≤ A.multiplicity p := A.two_le_multiplicity p
example (e : A.Flag) : A.sheet e.val.1 (A.mark e) = e.val.2.val := A.at_mark e
example {a b : A.Flag} (h : a.val.1 = b.val.1) (k : A.mark a = A.mark b) : a = b :=
  A.marks_distinct h k
example [ConnectedSpace X] : A.graph.Connected := A.graph_connected
example : Nat.card A.graph.edgeSet = Nat.card A.Flag := A.flags_count
example [Fintype A.Junction] : A.cycleRank = (∑ p : A.Junction, (A.multiplicity p - 1)) + 1 - n :=
  A.cycle_rank_eq
example (T : SimpleGraph (Fin n ⊕ A.Junction)) (h : T ≤ A.graph) (ht : T.IsTree) :
    (A.graph.edgeSet \ T.edgeSet).ncard = A.cycleRank := A.omitted_edges T h ht
example [ConnectedSpace X] [Fintype A.Junction] : ∃ T : SimpleGraph (Fin n ⊕ A.Junction),
    T ≤ A.graph ∧ T.IsTree ∧ (A.graph.edgeSet \ T.edgeSet).ncard + n =
      (∑ p : A.Junction, (A.multiplicity p - 1)) + 1 := A.spanning_tree_rank
example (p : X) (h : ∀ i, p ∈ range (A.sheet i)) (hn : 2 ≤ n) : A.cycleRank = 0 :=
  A.cycle_rank_tree (A.common_point_tree p h hn)

example (e : A.Flag) : A.wire e 0 = A.piece e.val.1 (A.mark e) := (A.wire_ends e).1
example (e : A.Flag) : A.wire e 1 = A.hub e.val.2 := (A.wire_ends e).2
example (i : Fin n) (z : S) : A.collapse (A.piece i z) = A.sheet i z := A.collapse_sheet i z
example (e : A.Flag) (t : I) : A.collapse (A.wire e t) = e.val.2.val := A.collapse_wire e t
example (p : A.Junction) : A.equivalence.symm p.val = A.hub p := A.equiv_hub p
example (e : A.Flag) (t : I) : A.equivalence (A.wire e t) = e.val.2.val :=
  (A.equiv_forward _).trans (A.collapse_wire e t)
example (p : A.realization) : (∃ i z, A.piece i z = p) ∨ (∃ j, A.hub j = p) ∨
    ∃ e t, A.wire e t = p := A.cases_point p
example {Z : Type} [TopologicalSpace Z] (s : Fin n → C(S, Z)) (j : A.Junction → Z)
    (e : A.Flag → C(I, Z)) (h : ∀ a, e a 0 = s a.val.1 (A.mark a) ∧ e a 1 = j a.val.2) :
    ∃! g : C(A.realization, Z), (∀ i x, g (A.piece i x) = s i x) ∧
      (∀ p, g (A.hub p) = j p) ∧ ∀ a t, g (A.wire a t) = e a t := A.assemble s j e h

example (j : A.Junction) : A.collapse ⁻¹' {j.val} =
    ⋃ e : {a : A.Flag // a.val.2 = j}, range (A.wire e.val) := A.junction_fiber j
example (i : Fin n) (x : S) (h : ∀ p : A.Junction, p.val ≠ A.sheet i x) :
    A.collapse ⁻¹' {A.sheet i x} = {A.piece i x} := A.ordinary_fiber i x h
example (a b : A.Flag) (s t : I) (hs : s ≠ 0 ∧ s ≠ 1) :
    A.wire a s = A.wire b t ↔ a = b ∧ s = t := (A.open_wire a s hs).2.2 b t
open ContinuousMap in
example : ∃ e : A.realization ≃ₕ X, (∀ z, e z = A.collapse z) ∧
    ∀ p : A.Junction, e.symm p.val = A.hub p := A.incidence_equivalence
