/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NetworkCherryPicking
public import Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability
public import MathlibExt.Combinatorics.Digraph.PathsBetween
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain

/-!
# A collision of modified μ-representations on nonbinary orchards

The two networks have four labelled leaves. Their vertices are numbered so that every child
precedes its parents. Paths are counted as lists of vertices, including the trivial path.
The reductions use `Phylogenetics.CherryCover.Orchard`: for a pair `(a,b)` the arc ending at
`b` comes first, since the ordinary cherry pick deletes its first leaf.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.OrchardMuRepresentation

open Phylogenetics.CherryCover NetworkCherryPicking
open TreeChildEmbeddedTreesIdentifiability (NetworkIso)

variable {X V : Type*} [DecidableEq V]

/-- The directed graph on `V` with an arc from `u` to `v` exactly when `(u, v) ∈ G`.
Loops are allowed. -/
def digraph (G : Finset (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ G

-- Split each path at its first step. Descending indices keep the new head out of the tail.
private lemma count_paths {n : ℕ} (G : Finset (Fin n × Fin n))
    (down : ∀ e ∈ G, e.2 < e.1) {v t : Fin n} (hne : v ≠ t) :
    ((digraph G).pathsBetween v t).card =
      ∑ u ∈ children G v, ((digraph G).pathsBetween u t).card := by
  have edge (u : Fin n) : u ∈ children G v ↔ (v, u) ∈ G := by
    simp [children]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun q _ => v :: q.2) ?_ ?_ ?_
  · rintro ⟨u, p⟩ h
    obtain ⟨hu, hp⟩ := Finset.mem_sigma.mp h
    dsimp only at hu hp ⊢
    obtain ⟨chain, nd, first, last⟩ := Digraph.mem_pathsBetween.mp hp
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp first
    have hchain := List.isChain_cons_cons.mpr (And.intro
      (show (digraph G).Adj v u from (edge u).mp hu) chain)
    have desc : (v :: u :: l).IsChain (· > ·) :=
      hchain.imp fun _ _ h => down _ h
    refine Digraph.mem_pathsBetween.mpr ⟨hchain, List.nodup_cons.mpr ⟨?_, nd⟩, rfl, ?_⟩
    · exact fun h => (lt_irrefl v) (desc.rel_cons h)
    · rwa [List.getLast?_cons_cons]
  · rintro ⟨u, p⟩ hp ⟨w, q⟩ hq he
    have eq : p = q := (List.cons.inj he).2
    subst q
    have a : p.head? = some u :=
      (Digraph.mem_pathsBetween.mp (Finset.mem_sigma.mp hp).2).2.2.1
    have b : p.head? = some w :=
      (Digraph.mem_pathsBetween.mp (Finset.mem_sigma.mp hq).2).2.2.1
    cases Option.some.inj (a.symm.trans b)
    rfl
  · intro p hp
    obtain ⟨chain, nd, first, last⟩ := Digraph.mem_pathsBetween.mp hp
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp first
    cases l with
    | nil => exact (hne (Option.some.inj last)).elim
    | cons u l =>
      obtain ⟨hu, hl⟩ := List.isChain_cons_cons.mp chain
      refine ⟨⟨u, u :: l⟩, Finset.mem_sigma.mpr ⟨(edge u).mpr hu,
        Digraph.mem_pathsBetween.mpr ⟨hl, nd.of_cons, rfl, ?_⟩⟩, rfl⟩
      rwa [List.getLast?_cons_cons] at last

/-- The degree and acyclicity conditions common to the planted and unplanted conventions.
Every non-root endpoint with one parent has zero or at least two children, and every
reticulation has just one child. -/
def RootedShape (ρ : V) (G : Finset (V × V)) : Prop :=
  (∃ rank : V → ℕ, ∀ e ∈ G, rank e.1 < rank e.2) ∧
    (parents G ρ).card = 0 ∧
    ∀ v ∈ (vertices G).erase ρ,
      ((parents G v).card = 1 ∧ (children G v).card ≠ 1) ∨
      (2 ≤ (parents G v).card ∧ (children G v).card = 1)

/-- Requiring a single child at the root recovers `Phylogenetics.CherryCover.IsNetwork`. -/
theorem planted_iff (ρ : V) (G : Finset (V × V)) :
    Phylogenetics.CherryCover.IsNetwork ρ G ↔
      RootedShape ρ G ∧ (children G ρ).card = 1 := by
  unfold Phylogenetics.CherryCover.IsNetwork RootedShape vertices
  tauto

/-- `RootedShape ρ G` requires a rank increasing along arcs, a parentless root, and
non-root endpoints with either one parent and zero or at least two children, or at
least two parents and exactly one child. Every non-root vertex is an endpoint,
the leaves are labelled bijectively, and the root branches unless there is just one taxon.
Arc sets have no parallel copies. -/
def IsNetworkOn [Fintype X] (ρ : V) (ι : X → V) (G : Finset (V × V)) : Prop :=
  RootedShape ρ G ∧ (Fintype.card X = 1 ∨ 2 ≤ (children G ρ).card) ∧
    (∀ v, v = ρ ∨ v ∈ vertices G) ∧ Function.Injective ι ∧
    ∀ v, (children G v).card = 0 ↔ v ∈ Finset.univ.image ι

/-- No arc runs from one reticulation to another. -/
def StackFree (G : Finset (V × V)) : Prop :=
  ∀ e ∈ G, 2 ≤ (parents G e.1).card → (parents G e.2).card < 2

/-- A non-root tree node has three children and every other vertex has degree at most three. -/
def OneTernary (G : Finset (V × V)) : Prop :=
  ∃ v, (parents G v).card = 1 ∧ (children G v).card = 3 ∧
    ∀ w, w ≠ v → (parents G w).card + (children G w).card ≤ 3

variable [Fintype V]

/-- In-degree followed by the number of directed paths to each labelled leaf. -/
noncomputable def modifiedVector (ι : X → V) (G : Finset (V × V)) (v : V) : ℕ × (X → ℕ) :=
  ((parents G v).card, fun x => ((digraph G).pathsBetween v (ι x)).card)

/-- The modified μ-representation, counting one occurrence per vertex. -/
noncomputable def representation (ι : X → V) (G : Finset (V × V)) :
    Multiset (ℕ × (X → ℕ)) :=
  Finset.univ.val.map (modifiedVector ι G)

private abbrev Node := Fin 14
private abbrev Taxon := Fin 4
private abbrev label (x : Taxon) : Node := x.castLE (by decide +kernel)

/-- First example, with 9 and 5 below 10 and with 0, 8 and 4 below 11. -/
private def left : Finset (Node × Node) :=
  {(4, 1), (5, 2), (6, 3), (7, 5), (7, 6), (8, 7), (9, 4), (9, 6),
   (10, 9), (10, 5), (11, 0), (11, 8), (11, 4), (12, 10), (12, 11), (13, 12), (13, 8)}

-- Exchange the two pairs of children. The extra child 0 stays under vertex 11.
private def right : Finset (Node × Node) :=
  {(4, 1), (5, 2), (6, 3), (7, 5), (7, 6), (8, 7), (9, 4), (9, 6),
   (10, 8), (10, 4), (11, 0), (11, 9), (11, 5), (12, 10), (12, 11), (13, 12), (13, 8)}

-- Coordinates in taxon order, with a row for each vertex, leaves first.
private def counts : Node → Taxon → ℕ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
    ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 1],
    ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 1], ![1, 1, 1, 1],
    ![1, 2, 2, 2], ![1, 2, 3, 3]]

private lemma vector_eq (G : Finset (Node × Node)) (down : ∀ e ∈ G, e.2 < e.1)
    (table : ∀ v x, counts v x =
      if v = label x then 1 else ∑ u ∈ children G v, counts u x) (v : Node) :
    modifiedVector label G v = ((parents G v).card, counts v) := by
  refine Prod.ext rfl ?_
  funext x
  change ((digraph G).pathsBetween v (label x)).card = counts v x
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rw [table v x]
    split
    · next h => rw [h, Digraph.pathsBetween_self, Finset.card_singleton]
    · next h =>
      rw [count_paths G down h]
      refine Finset.sum_congr rfl fun u hu => ih u (down (v, u) ?_)
      simpa [children] using hu

private lemma left_vector (v : Node) :
    modifiedVector label left v = ((parents left v).card, counts v) :=
  vector_eq left (by decide +kernel) (by decide +kernel) v

private lemma right_vector (v : Node) :
    modifiedVector label right v = ((parents right v).card, counts v) :=
  vector_eq right (by decide +kernel) (by decide +kernel) v

-- Only the first graph has a parent of leaf 0 with a child parenting leaf 1.
private lemma not_iso : ¬ NetworkIso (digraph left) label (digraph right) label := by
  rw [TreeChildEmbeddedTreesIdentifiability.networkIso_iff]
  rintro ⟨e, h, fix⟩
  have h₀ := (h 11 (label 0)).mp (by change (11, label 0) ∈ left; decide +kernel)
  have h₁ := (h 4 (label 1)).mp (by change (4, label 1) ∈ left; decide +kernel)
  rw [fix] at h₀ h₁
  have obstruction : ∀ p q : Node, (p, label 0) ∈ right → (p, q) ∈ right →
      (q, label 1) ∉ right := by decide +kernel
  exact obstruction _ _ h₀ ((h 11 4).mp (by change (11, 4) ∈ left; decide +kernel)) h₁

-- Each sequence ends at the single arc from root 13 to leaf 0.
private lemma left_orchard : Orchard 13 left := by
  apply Orchard.step (e := (4, 1)) (f := (11, 0)) (by decide +kernel)
  apply Orchard.step (e := (6, 3)) (f := (9, 1)) (by decide +kernel)
  apply Orchard.step (e := (5, 2)) (f := (10, 1)) (by decide +kernel)
  apply Orchard.step (e := (7, 3)) (f := (7, 2)) (by decide +kernel)
  apply Orchard.step (e := (8, 2)) (f := (11, 0)) (by decide +kernel)
  apply Orchard.step (e := (12, 1)) (f := (12, 0)) (by decide +kernel)
  apply Orchard.step (e := (13, 2)) (f := (13, 0)) (by decide +kernel)
  exact Orchard.leaf 0 (by decide +kernel)

private lemma right_orchard : Orchard 13 right := by
  apply Orchard.step (e := (5, 2)) (f := (11, 0)) (by decide +kernel)
  apply Orchard.step (e := (6, 3)) (f := (7, 2)) (by decide +kernel)
  apply Orchard.step (e := (4, 1)) (f := (9, 3)) (by decide +kernel)
  apply Orchard.step (e := (11, 3)) (f := (11, 0)) (by decide +kernel)
  apply Orchard.step (e := (8, 2)) (f := (10, 1)) (by decide +kernel)
  apply Orchard.step (e := (12, 1)) (f := (12, 0)) (by decide +kernel)
  apply Orchard.step (e := (13, 2)) (f := (13, 0)) (by decide +kernel)
  exact Orchard.leaf 0 (by decide +kernel)

/-- Two stack-free orchard networks on four taxa have equal modified μ-representations
but are not isomorphic fixing those taxa. Any two vertices matched by modified μ-vector
have the same out-degree. Each network has just one vertex of degree greater than three,
a non-root tree node with three children.

Source: Christopher Reichling, Leo van Iersel and Yukihiro Murakami, "Metrics for classes of
semi-binary phylogenetic networks using μ-representations", Advances in Applied Mathematics
172 (2026), 102953, <https://doi.org/10.1016/j.aam.2025.102953>; numbering as in
arXiv:2412.05107: Definition 1, Theorem 2 and Figure 8 (Section 3.4) (not read; unverified).

Source: G. Cardona, F. Rosselló, G. Valiente, "Comparison of tree-child phylogenetic networks",
IEEE/ACM Transactions on Computational Biology and Bioinformatics 6 (2009) 552–569,
<https://doi.org/10.1109/TCBB.2007.70270> (μ-representation encodes tree-child networks)
(not read; unverified). -/
theorem exists_nonbinary_collision :
    ∃ (ι : Fin 4 → Fin 14) (G H : Finset (Fin 14 × Fin 14)),
      IsNetworkOn 13 ι G ∧ IsNetworkOn 13 ι H ∧ StackFree G ∧ StackFree H ∧
      Orchard 13 G ∧ Orchard 13 H ∧ OneTernary G ∧ OneTernary H ∧
      ¬ NetworkIso (digraph G) ι (digraph H) ι ∧ representation ι G = representation ι H ∧
      ∀ v w, modifiedVector ι G v = modifiedVector ι H w →
        (children G v).card = (children H w).card := by
  refine ⟨label, left, right, ?_, ?_, ?_, ?_, left_orchard, right_orchard, ?_, ?_,
    not_iso, ?_, ?_⟩
  · refine ⟨⟨⟨fun i => 14 - i.val, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩
  · refine ⟨⟨⟨fun i => 14 - i.val, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩
  · unfold StackFree
    decide +kernel
  · unfold StackFree
    decide +kernel
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · refine Multiset.map_congr rfl fun v _ => ?_
    rw [left_vector, right_vector]
    have h : ∀ i : Node, (parents left i).card = (parents right i).card := by decide +kernel
    rw [h]
  · intro v w
    rw [left_vector, right_vector]
    revert v w
    decide +kernel

end Domains.Biology.Phylogenetics.OrchardMuRepresentation
