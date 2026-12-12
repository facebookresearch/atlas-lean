/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.SymmDiff

/-!
# Generalized nearest-neighbor interchanges on node-labeled trees

Use each label as its vertex name, including at internal vertices. The trees are unrooted
and need not be binary. A move across an edge can reattach any selection of branches at
its two ends, not just one branch from each side.

## References

* K. Jahn, N. Beerenwinkel and L. Zhang, “The Bourque distances for mutation trees of cancers”,
  Definition 1 and Propositions 2–3, <https://doi.org/10.1186/s13015-021-00188-3>.
-/

@[expose] public section

namespace SimpleGraph.NodeLabeledTree

/-- A tree with exactly one vertex for each label in `L`. There are no unlabeled vertices. -/
abbrev Tree (L : Type*) := {G : SimpleGraph L // G.IsTree}

variable {L : Type*}

/-- Two such trees are equal exactly when some graph isomorphism fixes every label. -/
theorem eq_iff_exists_iso_fixing_labels (S T : Tree L) :
    S = T ↔ ∃ e : S.val ≃g T.val, ∀ x, e x = x := by
  constructor
  · rintro rfl
    exact ⟨Iso.refl, fun _ => rfl⟩
  · rintro ⟨e, he⟩
    apply Subtype.ext
    ext x y
    simpa only [he] using (e.map_rel_iff (a := x) (b := y)).symm

/-- The pivot `a–b` is retained. Away from it all adjacencies are fixed. For each other
vertex `x`, its two incidences to `a` and `b` are either retained together or exchanged.
Choosing the exchanged vertices is precisely choosing subsets of the two sets of branches. -/
structure InterchangesAt (G H : SimpleGraph L) (a b : L) : Prop where
  pivot : G.Adj a b
  pivot' : H.Adj a b
  outside : ∀ x, x ≠ a → x ≠ b → ∀ y, y ≠ a → y ≠ b → (G.Adj x y ↔ H.Adj x y)
  branches : ∀ x, x ≠ a → x ≠ b →
    ((G.Adj a x ↔ H.Adj a x) ∧ (G.Adj b x ↔ H.Adj b x)) ∨
    ((G.Adj a x ↔ H.Adj b x) ∧ (G.Adj b x ↔ H.Adj a x))

theorem InterchangesAt.symm {G H : SimpleGraph L} {a b : L} (h : InterchangesAt G H a b) :
    InterchangesAt H G a b where
  pivot := h.pivot'
  pivot' := h.pivot
  outside x ha hb y hc hd := (h.outside x ha hb y hc hd).symm
  branches x ha hb := (h.branches x ha hb).elim
    (fun p => Or.inl ⟨p.1.symm, p.2.symm⟩) (fun p => Or.inr ⟨p.2.symm, p.1.symm⟩)

/-- The move graph on all trees on the fixed labels. Empty selections produce no edge from a
state to itself; discarding such steps does not change a shortest transformation. -/
def interchangeGraph (L : Type*) : SimpleGraph (Tree L) where
  Adj S T := S ≠ T ∧ ∃ a b, InterchangesAt S.val T.val a b
  symm := ⟨fun _ _ ⟨hne, a, b, h⟩ => ⟨hne.symm, a, b, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The shortest walk in the interchange graph. Extended distance uses `⊤`, not zero, when no
walk exists; the RF upper bound in the finite-label statement therefore entails reachability. -/
noncomputable def gnniDist (S T : Tree L) : ℕ∞ := (interchangeGraph L).edist S T

/-- The unordered bipartition induced by the edge `u–v` of `T`: each label belongs to the
side of the endpoint to which it is closer. For a nonedge, ties can occur; `splits` only
uses this function on edges. -/
noncomputable def edgeSplit [Fintype L] (T : Tree L) : Sym2 L → Sym2 (Finset L) := by
  classical
  exact Sym2.lift ⟨fun u v => s(Finset.univ.filter fun x => T.val.dist x u < T.val.dist x v,
    Finset.univ.filter fun x => T.val.dist x v < T.val.dist x u), fun _ _ => Sym2.eq_swap⟩

/-- All edge-induced splits, including those of pendant edges, counted without orientation. -/
noncomputable def splits [Fintype L] (T : Tree L) : Finset (Sym2 (Finset L)) := by
  classical
  exact T.val.edgeFinset.image (edgeSplit T)

theorem mem_splits_iff [Fintype L] (T : Tree L) (p : Sym2 (Finset L)) :
    p ∈ splits T ↔ ∃ e ∈ T.val.edgeSet, edgeSplit T e = p := by
  classical
  simp [splits, mem_edgeFinset]

open scoped symmDiff in
/-- Robinson–Foulds distance on trees labeled at every vertex: the size of the symmetric
difference of their sets of unordered edge splits. -/
noncomputable def rfDist [Fintype L] (S T : Tree L) : ℕ := by
  classical
  exact (splits S ∆ splits T).card

end SimpleGraph.NodeLabeledTree
