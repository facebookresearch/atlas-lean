/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# TREE t-SPANNER (fixed t ≥ 4): definitions

Definitions for TREE `t`-SPANNER used by `CSLibExt.Complexity.NPComplete.TreeTSpannerMemNP` and
`CSLibExt.Complexity.NPComplete.TreeTSpannerHardness`.

## References

* [L. Cai and D. G. Corneil, *Tree spanners*, SIAM Journal on Discrete Mathematics 8 (1995),
  359-387 (NP-completeness for fixed `t ≥ 4`)][cai1995treespanners] (not read; unverified).
* [I. Papoutsakis, *Tree spanners of bounded degree graphs*, arXiv:1503.06822v5 (Section 1,
  attribution of NP-completeness for each `t ≥ 4`; Section 2, Definition 1, definition of a tree
  `t`-spanner)][papoutsakis2016bounded] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev TreeTSpannerInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : TreeTSpannerInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, …, n - 1` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : TreeTSpannerInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- `G` has a tree `t`-spanner: a spanning tree `T` of `G` (a tree `T ≤ G` on all vertices of
`G`) with `d_T(u, v) ≤ t · d_G(u, v)` for all `u, v`. -/
def TreeTSpannerFeasible (t : ℕ) (i : TreeTSpannerInstance) : Prop :=
  ∃ T : SimpleGraph (Fin i.1), T ≤ Graph i ∧ T.IsTree ∧
    ∀ u v, T.edist u v ≤ (t : ℕ∞) * (Graph i).edist u v

open Classical in
/-- TREE `t`-SPANNER, for the fixed `t`, as a decision problem over bitstrings. -/
noncomputable def treeTSpannerDec (t : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreeTSpannerInstance) x with
  | some i => decide (WellFormed i ∧ TreeTSpannerFeasible t i)
  | none => false

-- Edge-wise stretch at most `t > 0` implies all-pairs stretch at most `t`.
theorem edist_le_mul_of_adj_le {V : Type*} {G T : SimpleGraph V} {t : ℕ} (ht : 0 < t)
    (h : ∀ u v, G.Adj u v → T.edist u v ≤ t) (u v : V) :
    T.edist u v ≤ (t : ℕ∞) * G.edist u v := by
  by_cases ht' : G.edist u v = ⊤
  · rw [ht', ENat.mul_top (by exact_mod_cast ht.ne')]
    exact le_top
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top ht'
  rw [← hp]
  clear ht' hp
  induction p with
  | nil => simp
  | @cons a b c ha p ih =>
    refine (SimpleGraph.edist_triangle (v := b)).trans ?_
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm (_ * _)]
    exact add_le_add (h a b ha) ih

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
