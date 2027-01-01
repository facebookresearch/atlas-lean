/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/63.lean` (google-deepmind/formal-conjectures, commit
b82b08faa9006484021c12005ab41287fb2ffb69):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ENat.Basic
import MathlibExt.GraphTheory.PowerCycle.Gadgets
import MathlibExt.Combinatorics.SimpleGraph.DegeneracyColoring
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

/-!
# Cycles of power-of-two length in graphs of infinite chromatic number

A maximum cut has at least half the neighbors of each vertex across the cut. The
bipartite bound thus gives a uniform degeneracy bound on finite subgraphs
when a tail of the powers is missing. Compactness turns their colorings into a
coloring of the full graph.
-/

open SimpleGraph Finset

namespace MathlibExt.GraphTheory.PowerCycle

universe u
variable {V : Type u} {G : SimpleGraph V} {N D : ℕ}

private def crossing (G : SimpleGraph V) (d : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ d x ≠ d y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem inherits {A : Type u} {H : SimpleGraph A} (hf : Avoids G N)
    (f : A → V) (hi : Function.Injective f) (h : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) :
    Avoids H N := by
  rintro j hj ⟨x, l, p, hd, he⟩
  exact hf j hj ⟨f x, l.map f, p.map h, hd.map hi, by simpa using he⟩

private theorem few [Finite V] (hf : Avoids G N) (X : Finset V) (hx : X.Nonempty)
    (lim : ∀ {A : Type u} (H : SimpleGraph A) (S : Finset A),
      (∃ d : A → Bool, ∀ u v, H.Adj u v → d u ≠ d v) → Avoids H N → size H S ≤ D * S.card) :
    ∃ v ∈ X, (nbr G X v).card ≤ 2 * D := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨d, -, best⟩ := univ.exists_max_image (fun c : V → Bool => size (crossing G c) X)
    ⟨fun _ => false, mem_univ _⟩
  let H := crossing G d
  have h := lim H X ⟨d, fun _ _ g => g.2⟩ (inherits hf id Function.injective_id (fun _ _ g => g.1))
  have count : size H X = ∑ v ∈ X, (nbr H X v).card := by
    simp only [size, interedges_def, card_filter, sum_product, nbr]
  obtain ⟨v, hv, small⟩ : ∃ v ∈ X, (nbr H X v).card ≤ D := by
    by_contra! g
    have lt := sum_lt_sum_of_nonempty hx g
    rw [sum_const, smul_eq_mul, mul_comm, ← count] at lt
    exact h.not_gt lt
  -- Flipping v affects exactly the crossing edges counted at v.
  let d' : V → Bool := Function.update d v (!d v)
  let K := crossing G d'
  have same : size K (X \ {v}) = size H (X \ {v}) := by
    unfold size
    congr 1
    ext ⟨a, b⟩
    simp only [mk_mem_interedges_iff, mem_sdiff, mem_singleton]
    by_cases ha : a = v
    · simp [ha]
    by_cases hb : b = v
    · simp [hb]
    simp [K, H, crossing, d', Function.update_of_ne ha, Function.update_of_ne hb]
  have flip : (nbr K X v).card ≤ (nbr H X v).card := by
    have e := best d' (mem_univ _)
    change size K X ≤ size H X at e
    rw [← size_remove K X {v}, ← size_remove H X {v}, same, incident_single hv,
      incident_single hv] at e
    omega
  have sub : nbr G X v ⊆ nbr H X v ∪ nbr K X v := by
    intro u hu
    obtain ⟨huX, adj⟩ := mem_nbr.mp hu
    by_cases e : d v = d u
    · refine mem_union_right _ (mem_nbr.mpr ⟨huX, adj, ?_⟩)
      simp [d', Function.update_of_ne adj.ne.symm, e]
    exact mem_union_left _ (mem_nbr.mpr ⟨huX, adj, e⟩)
  exact ⟨v, hv, (card_le_card sub).trans ((card_union_le _ _).trans (by omega))⟩

private theorem bounded (hf : Avoids G N) : G.chromaticNumber ≠ ⊤ := by
  classical
  obtain ⟨D, lim⟩ := linear_bound.{u} N
  refine ne_of_lt (lt_of_le_of_lt (Colorable.chromaticNumber_le (n := 2 * D + 1) ?_)
    (ENat.natCast_lt_top _))
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro S hS
  letI : Fintype S.verts := hS.fintype
  let H := S.coe
  have hH : Avoids H N := inherits hf Subtype.val Subtype.val_injective fun _ _ h => S.adj_sub h
  have deg : H.IsDegenerate (2 * D) := by
    intro W hW _
    obtain ⟨v, hv, hd⟩ := few hH W.toFinset (by simpa using hW) lim
    have eq : H.neighborSet v ∩ W = (nbr H W.toFinset v : Set S.verts) := by
      ext u
      simp [and_comm]
    exact ⟨v, by simpa using hv, by rw [eq, Set.ncard_coe_finset]; exact hd⟩
  exact Classical.choice deg.colorable

end MathlibExt.GraphTheory.PowerCycle

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem63Wanted

/-! Source record `FC-ErdosProblem63`, ported from FormalConjectures
`ErdosProblems/63.lean` (`theorem erdos_63`) and checked against
erdosproblems.com/63. `cycleLengths` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `chromaticNumber` is Mathlib's. The
`answer(True)` wrapper is elaborated to a direct proposition. Status:
resolved true (Mihók–Erdős conjecture, solved via Liu–Montgomery [LiMo20]). -/

/-- **Statement of Erdős Problem 63.** The proposition that every simple graph $G$ with infinite
chromatic number has cycles of length $2^n$ for infinitely many $n$: for every natural number
$N$ there is some $n \ge N$ such that $G$ contains a cycle of length $2^n$. -/
def conjecture : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V), G.chromaticNumber = ⊤ →
    ∀ N : ℕ, ∃ n ≥ N, 2 ^ n ∈ G.cycleLengths

/--
**Erdős Problem 63 (Liu–Montgomery).** Every simple graph $G$ with infinite chromatic number has
cycles of length $2^n$ for infinitely many $n$: for every natural number $N$ there is some
$n \ge N$ such that $G$ contains a cycle of length $2^n$.

Source: Liu–Montgomery [LiMo20], per erdosproblems.com/63, https://www.erdosproblems.com/63.
Moved from `OpenConjectures/GraphTheory/ErdosProblem63`.
-/
public theorem conjecture_holds : conjecture := by
  intro V G h N
  by_contra! bad
  refine PowerCycle.bounded (G := G) (N := max N 2) ?_ h
  intro j hj c
  have h4 : 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ j by omega)
  exact bad j (by omega) (c.mem (by omega))

end MathlibExt.GraphTheory.ErdosProblem63Wanted
