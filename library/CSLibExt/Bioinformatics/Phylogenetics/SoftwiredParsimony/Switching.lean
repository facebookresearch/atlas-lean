/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Selecting one parent at each nonroot

A switching is a dependent function with no choice at the root. Indegree-one vertices
contribute a singleton factor. No restriction on outdegrees is needed.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset Relation

variable {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V)

/-- A choice of one original parent for every vertex other than `r`. -/
abbrev Switch := (v : {a : V // a ≠ r}) → ↥(G.parentsOf v.val)

/-- A numbering by a topological order of the finite acyclic digraph. -/
noncomputable def level (hd : G.IsAcyclic) (v : V) : ℕ :=
  (hd.exists_isTopologicalOrder.choose v).val

omit [DecidableRel G.Adj] in
/-- By `Digraph.IsAcyclic.exists_isTopologicalOrder`, the level strictly increases
along each arc of a finite acyclic digraph. -/
theorem level_lt (hd : G.IsAcyclic) {u v : V} (h : G.Adj u v) :
    level G hd u < level G hd v := hd.exists_isTopologicalOrder.choose_spec h

/-- Reachability from the root ensures that a switching exists. -/
theorem switch_nonempty (hr : ∀ v, ReflTransGen G.Adj r v) : Nonempty (Switch G r) := by
  have h (v : {a : V // a ≠ r}) : Nonempty ↥(G.parentsOf v.val) := by
    obtain ⟨u, _, hu⟩ := (hr v.val).cases_tail.resolve_left v.property
    exact ⟨u, Digraph.mem_parentsOf.mpr hu⟩
  exact ⟨fun v => Classical.choice (h v)⟩

variable [DecidableEq V]

/-- The selected predecessor, extended by the root itself at the root. -/
def parent (s : Switch G r) (v : V) := if h : v = r then r else (s ⟨v, h⟩).val

/-- Use `Digraph.mem_parentsOf` to read the selected parent as an actual predecessor
at a nonroot. -/
theorem parent_adj (s : Switch G r) {v : V} (hv : v ≠ r) : G.Adj (parent G r s v) v := by
  rw [parent, dite_eq_right hv]
  exact Digraph.mem_parentsOf.mp (s ⟨v, hv⟩).property

/-- The parent map of a switching decreases the topological level off the root. -/
theorem parent_lt (hd : G.IsAcyclic) (s : Switch G r) {v : V} (hv : v ≠ r) :
    level G hd (parent G r s v) < level G hd v :=
  level_lt G hd (parent_adj G r s hv)

/-- The spanning digraph obtained by retaining the selected incoming arcs. -/
def selected (s : Switch G r) : Digraph V where
  Adj u v := v ≠ r ∧ parent G r s v = u

/-- Each switching of an acyclic digraph gives a spanning rooted tree using only original arcs. -/
theorem selected_tree (hd : G.IsAcyclic) (s : Switch G r) :
    selected G r s ≤ G ∧ (selected G r s).IsRootedTree r := by
  have sub : selected G r s ≤ G := by
    intro u v h
    exact h.2 ▸ parent_adj G r s h.1
  refine ⟨sub, Digraph.isRootedTree_iff.mpr ⟨fun _ h => h.1 rfl, ?_, ?_⟩⟩
  · exact fun v hv => ⟨parent G r s v, ⟨hv, rfl⟩, fun _ h => h.2.symm⟩
  · intro v
    induction v using (Digraph.isAcyclic_iff_wellFounded.mp hd).induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v
        exact .refl
      · exact (ih _ (parent_adj G r s hv)).tail ⟨hv, rfl⟩

/-- The product of the indegrees at all vertices with at least two parents. -/
def switchBound : ℕ := ∏ v ∈ univ.filter (fun v => 2 ≤ (G.parentsOf v).card), (G.parentsOf v).card

/-- For a finite acyclic digraph reachable from `r`, the number of independent choices of
parents equals the product of indegrees at reticulations. -/
theorem card_switch (hd : G.IsAcyclic) (hr : ∀ v, ReflTransGen G.Adj r v) :
    Fintype.card (Switch G r) = switchBound G := by
  have root : G.parentsOf r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    exact hd r (TransGen.tail' (hr v) (Digraph.mem_parentsOf.mp hv))
  have eq : Fintype.card (Switch G r) = ∏ v ∈ univ.erase r, (G.parentsOf v).card := by
    rw [prod_subtype (p := fun x : V => x ≠ r) (F := inferInstance) _ (by simp)]
    simp [Switch, Fintype.card_pi]
  rw [eq, switchBound]
  symm
  apply prod_subset
  · intro v hv
    have hv' := (mem_filter.mp hv).2
    exact mem_erase.mpr ⟨by rintro rfl; simp [root] at hv', mem_univ _⟩
  · intro v hv h
    have hv' := (mem_erase.mp hv).1
    have pos : 0 < (G.parentsOf v).card := by
      obtain ⟨u, _, hu⟩ := (hr v).cases_tail.resolve_left hv'
      exact card_pos.mpr ⟨u, Digraph.mem_parentsOf.mpr hu⟩
    simp at h
    omega

/-- A finite parent table with root `r`, nonroots `B`, and a strictly decreasing rank. -/
def Ranked (B : Finset V) (p : V → V) (h : V → ℕ) : Prop :=
  r ∉ B ∧ ∀ v ∈ B, p v ∈ insert r B ∧ h (p v) < h v

/-- Arcs in a parent table, oriented from parent to child. -/
def arcs (B : Finset V) (p : V → V) := B.image fun v => (p v, v)

omit [Fintype V] in
/-- A pair is an arc exactly when it ends in `B` and starts at that vertex's parent. -/
theorem mem_arcs {B : Finset V} {p : V → V} {x y : V} :
    (x, y) ∈ arcs B p ↔ y ∈ B ∧ p y = x := by
  simp [arcs]

end Cslib.Bioinformatics.Phylogenetics.Parsimony
