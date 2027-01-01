/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.List

/-!
# Rooted non-plane trees

A rooted plane tree records the order of the children of every vertex. Forgetting that order gives
the rooted non-plane trees, also called rooted unordered trees. This file defines them as classes
of plane trees, with the number of vertices as size.

Rooted plane trees are the rooted ordered trees `Cslib.Algorithms.Lean.EulerTourTree.Tree` with
vertex labels in `Unit`, and their size is `Tree.size`, the number of vertices.

## Main definitions

* `ReorderEquiv s t`: the plane trees `s` and `t` differ only in the order of children.
* `NonPlaneTree`: the classes of plane trees for `ReorderEquiv`, with `NonPlaneTree.mk`.
* `NonPlaneTree.size`: the number of vertices of a representative.
* `nonPlaneTreeClass`: the rooted non-plane trees, graded by size, as a combinatorial class.

## Main results

* `reorderEquiv_equivalence`: `ReorderEquiv` is an equivalence relation.
* `ReorderEquiv.size_eq`: related plane trees have the same number of vertices.

## Related definitions

For trees with labelled vertices, `LabeledTree.Iso` in
`CSLibExt.Bioinformatics.Phylogenetics.HistorySubpartitionDAG` is the corresponding relation, given
there as an inductive predicate. The type `NonPlaneTree` of
`MathlibExt.Combinatorics.Enumerative.PerfectPhylogenyCount` holds binary trees with labelled
leaves, where only the two subtrees of an internal vertex are exchanged.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§I.5.2, p. 71)
  (not read; unverified)][flajolet2009analytic]
-/

@[expose] public section

namespace Cslib.Combinatorics

open Cslib.Algorithms.Lean.EulerTourTree (Tree)

/-- **Plane trees equal up to the order of children.** Let $s$ and $t$ be rooted plane trees, that
is, finite rooted trees with unlabelled vertices in which the children of each vertex are ordered.
Let $s_1, \dots, s_k$ and $t_1, \dots, t_l$ be the lists of child subtrees of their roots. The
relation $s \approx t$ is defined by recursion on the number of vertices of $s$: it holds when
$k = l$ and there is a permutation $\pi$ of $\{1, \dots, k\}$ with $s_i \approx t_{\pi(i)}$ for
every $i$. For $k = l = 0$ the empty permutation qualifies, so the one-vertex tree is related to
itself.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§I.5.2, p. 71)
(not read; unverified)][flajolet2009analytic], for the convention that the order of children is
disregarded; the recursion is written out here. -/
def ReorderEquiv : Tree Unit → Tree Unit → Prop
  | .node _ ss, .node _ ts =>
    ∃ h : ss.length = ts.length, ∃ π : Equiv.Perm (Fin ss.length),
      ∀ i, ReorderEquiv ss[i] ts[(π i).cast h]
termination_by s => s.size
decreasing_by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Tree.size) (List.getElem_mem i.isLt))
  simp only [Tree.size, Fin.getElem_fin]
  omega

-- A permutation of the positions is a bijection between the positions of the two lists, whose
-- existence already forces the lengths to agree.
theorem reorderEquiv_node_iff {u v : Unit} {ss ts : List (Tree Unit)} :
    ReorderEquiv (.node u ss) (.node v ts) ↔
      ∃ σ : Fin ss.length ≃ Fin ts.length, ∀ i, ReorderEquiv ss[i] ts[σ i] := by
  rw [ReorderEquiv]
  constructor
  · rintro ⟨h, π, hπ⟩
    exact ⟨π.trans (finCongr h), hπ⟩
  · rintro ⟨σ, hσ⟩
    have h : ss.length = ts.length := Fin.equiv_iff_eq.1 ⟨σ⟩
    exact ⟨h, σ.trans (finCongr h).symm, hσ⟩

namespace ReorderEquiv

theorem refl (s : Tree Unit) : ReorderEquiv s s := by
  induction s using Tree.children_ind with
  | node r ss ih =>
    exact reorderEquiv_node_iff.2 ⟨Equiv.refl _, fun i => ih _ (List.getElem_mem i.isLt)⟩

theorem symm {s t : Tree Unit} (h : ReorderEquiv s t) : ReorderEquiv t s := by
  induction s using Tree.children_ind generalizing t with
  | node r ss ih =>
    obtain ⟨r', ts⟩ := t
    obtain ⟨σ, hσ⟩ := reorderEquiv_node_iff.1 h
    refine reorderEquiv_node_iff.2 ⟨σ.symm, fun j => ?_⟩
    simpa only [Equiv.apply_symm_apply, Fin.getElem_fin] using
      ih _ (List.getElem_mem (σ.symm j).isLt) (hσ (σ.symm j))

theorem trans {s t u : Tree Unit} (h₁ : ReorderEquiv s t) (h₂ : ReorderEquiv t u) :
    ReorderEquiv s u := by
  induction s using Tree.children_ind generalizing t u with
  | node r ss ih =>
    obtain ⟨r', ts⟩ := t
    obtain ⟨r'', us⟩ := u
    obtain ⟨σ, hσ⟩ := reorderEquiv_node_iff.1 h₁
    obtain ⟨τ, hτ⟩ := reorderEquiv_node_iff.1 h₂
    exact reorderEquiv_node_iff.2
      ⟨σ.trans τ, fun i => ih _ (List.getElem_mem i.isLt) (hσ i) (hτ (σ i))⟩

-- Related plane trees have the same number of vertices.
theorem size_eq {s t : Tree Unit} (h : ReorderEquiv s t) : s.size = t.size := by
  induction s using Tree.children_ind generalizing t with
  | node r ss ih =>
    obtain ⟨r', ts⟩ := t
    obtain ⟨σ, hσ⟩ := reorderEquiv_node_iff.1 h
    simp only [Tree.size, ← Fin.sum_univ_fun_getElem]
    exact congrArg (1 + ·) (Fintype.sum_equiv σ _ _ fun i => ih _ (List.getElem_mem i.isLt) (hσ i))

end ReorderEquiv

-- The relation is an equivalence relation, so its classes partition the plane trees.
theorem reorderEquiv_equivalence : Equivalence ReorderEquiv :=
  ⟨ReorderEquiv.refl, ReorderEquiv.symm, ReorderEquiv.trans⟩

-- The setoid whose classes are the rooted non-plane trees. It is not a global instance, as other
-- developments use `Tree Unit` for ordered trees.
@[nolint docBlame]
def reorderSetoid : Setoid (Tree Unit) :=
  ⟨ReorderEquiv, reorderEquiv_equivalence⟩

/-- **Rooted non-plane tree.** A rooted plane tree is a finite rooted tree with unlabelled vertices
in which the children of each vertex are ordered. For rooted plane trees $s$ and $t$ with lists of
child subtrees $s_1, \dots, s_k$ and $t_1, \dots, t_l$, define $s \approx t$ by recursion on the
number of vertices of $s$: it holds when $k = l$ and there is a permutation $\pi$ of
$\{1, \dots, k\}$ with $s_i \approx t_{\pi(i)}$ for every $i$, where the empty permutation is
allowed for $k = l = 0$. This is an equivalence relation. A rooted non-plane tree, also called a
rooted unordered tree, is an equivalence class of rooted plane trees for $\approx$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§I.5.2, p. 71)
(not read; unverified)][flajolet2009analytic], for the convention that the order of children is
disregarded; the equivalence relation is written out here. -/
def NonPlaneTree : Type :=
  Quotient reorderSetoid

namespace NonPlaneTree

-- The class of a plane tree.
@[nolint docBlame]
def mk (t : Tree Unit) : NonPlaneTree :=
  Quotient.mk reorderSetoid t

theorem mk_eq_mk_iff {s t : Tree Unit} : mk s = mk t ↔ ReorderEquiv s t :=
  Quotient.eq (r := reorderSetoid)

theorem mk_surjective : Function.Surjective mk :=
  Quotient.mk_surjective

/-- **Size of a rooted non-plane tree.** The size of a rooted non-plane tree, an equivalence class
of rooted plane trees that differ only in the order of children, is the number of vertices of any
plane tree in the class, the root included. All plane trees in one class have the same number of
vertices.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§I.5.2, p. 71)
(not read; unverified)][flajolet2009analytic], for the trees; that the size does not depend on the
plane tree is derived here. -/
def size : NonPlaneTree → ℕ :=
  Quotient.lift Tree.size fun _ _ h => ReorderEquiv.size_eq h

@[simp] theorem size_mk (t : Tree Unit) : (mk t).size = t.size :=
  rfl

end NonPlaneTree

-- There are finitely many plane trees with at most `n` vertices: the root has at most `n - 1`
-- children, each the root of a tree with at most `n - 1` vertices. The induction is that of the
-- private lemma `finite_size_le` in `Domains.Biology.ComputationalBiology.RNABranchingPolytopeFan`.
private theorem finite_size_le (n : ℕ) : {t : Tree Unit | t.size ≤ n}.Finite := by
  induction n with
  | zero => exact Set.finite_empty.subset fun t ht => absurd t.size_pos (Nat.not_lt.2 ht)
  | succ n ih =>
    have : Finite {t : Tree Unit // t.size ≤ n} := ih.to_subtype
    refine ((List.finite_length_le {t : Tree Unit // t.size ≤ n} n).image
      fun cs => Tree.node () (cs.map Subtype.val)).subset ?_
    rintro ⟨_, cs⟩ ht
    have hsum : (cs.map Tree.size).sum ≤ n := by
      simp only [Set.mem_ofPred_eq, Tree.size] at ht
      omega
    have hmem : ∀ c ∈ cs, c.size ≤ n := fun c hc =>
      (List.le_sum_of_mem (List.mem_map_of_mem hc)).trans hsum
    have hlen : (cs.map Tree.size).length ≤ (cs.map Tree.size).sum :=
      List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun c _ => c.size_pos)
    exact ⟨cs.attachWith _ hmem, by simpa using hlen.trans hsum, by simp⟩

private theorem countable_planeTree : Countable (Tree Unit) :=
  Set.countable_univ_iff.1 <| (Set.countable_iUnion fun n => (finite_size_le n).countable).mono
    fun t _ => Set.mem_iUnion.2 ⟨t.size, le_refl t.size⟩

/-- **Combinatorial class of rooted non-plane trees.** The objects of the class $\mathcal H$ are
the rooted non-plane trees: the equivalence classes of rooted plane trees for the relation
$\approx$ defined recursively by $s \approx t$ when the lists of child subtrees $s_1, \dots, s_k$
of $s$ and $t_1, \dots, t_l$ of $t$ have $k = l$ and some permutation $\pi$ of $\{1, \dots, k\}$
satisfies $s_i \approx t_{\pi(i)}$ for every $i$. The size of an object is the number of vertices
of a representative, the root included. There are countably many objects, and finitely many of each
size.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§I.5.2, p. 71)
(not read; unverified)][flajolet2009analytic], for the trees; that they are countably many, with
finitely many of each size, is derived here. -/
def nonPlaneTreeClass : MetaMathlibExt.CombinatorialClass where
  Obj := NonPlaneTree
  countable_obj := by
    have := countable_planeTree
    exact NonPlaneTree.mk_surjective.countable
  size := NonPlaneTree.size
  finite_layer n := by
    refine Set.Finite.to_subtype (s := {x : NonPlaneTree | x.size = n})
      (((finite_size_le n).image NonPlaneTree.mk).subset fun x hx => ?_)
    obtain ⟨t, rfl⟩ := NonPlaneTree.mk_surjective x
    exact ⟨t, le_of_eq hx, rfl⟩

end Cslib.Combinatorics
