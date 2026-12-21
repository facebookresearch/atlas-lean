/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CherryCoverCharacterization
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Domains.Biology.Phylogenetics.MLSupertree.TreeSpace
public import Mathlib.Combinatorics.Digraph.Orientation
public import MathlibExt.Combinatorics.Digraph.SafeSequences
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

/-!
# Binets and typed splits

Use finite arc sets with natural-number vertex names. The sinks themselves are the taxon
labels. This lets restrictions keep their labels through vertex suppression. Internal names are
local to each network: display compares the result with a target by a leaf-fixing isomorphism.
For binary level-1 inputs we can instead record just the two labels and a bit.

## References

* [L. van Iersel, V. Moulton, E. de Swart and T. Wu, *Binets: fundamental building blocks for
  phylogenetic networks* (§§2, 4, 7)][vanIerselEtAl2017Binets].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.Binets

open Phylogenetics.CherryCover (parents children suppress)
open FewReticulationNetworkCounts (IsNetwork IsReticulation)
open MathlibExt.Combinatorics.Digraph.SafeSequences (IsCutnode)
open Relation (ReflTransGen)

/-- Directed arcs, without multiplicities. -/
abbrev Arcs := Finset (ℕ × ℕ)

/-- The vertex set consists of the endpoints of the arcs. -/
def vertices (E : Arcs) : Finset ℕ := E.image Prod.fst ∪ E.image Prod.snd

/-- The digraph on the endpoints of `E`. -/
def graph (E : Arcs) : Digraph (vertices E) where
  Adj u v := (u.val, v.val) ∈ E

/-- Adjacency is decidable by membership in the arc set. -/
instance instDecidableRelGraphAdj (E : Arcs) : DecidableRel (graph E).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val, v.val) ∈ E))

/-- Taxon labels: heads of arcs that are not tails of any arc. -/
def taxa (E : Arcs) : Finset ℕ := E.image Prod.snd \ E.image Prod.fst

/-- A lowest stable ancestor of `Y` is outside `Y`, lies on every path from `r` to a
member of `Y`, and is reachable from every other vertex with these properties.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§2.3)][vanIerselEtAl2017Binets]. -/
def IsLSA (E : Arcs) (r : vertices E) (Y : Finset ℕ) (v : vertices E) : Prop :=
  let stable := fun u : vertices E =>
    u.val ∉ Y ∧ ∀ x : vertices E, x.val ∈ Y → IsCutnode (graph E) r x u
  stable v ∧ ∀ u, stable u → ReflTransGen (graph E).Adj u v

/-- A recoverable phylogenetic network on `X`: a DAG with one root, leaves `X` of
in-degree one and no vertex of in- and out-degree one. The root must be the lowest stable
ancestor of the leaves. There are no binary degree constraints here.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§§2.1–2.3, including the standing recoverability convention)][vanIerselEtAl2017Binets]. -/
def NetworkOn (X : Finset ℕ) (E : Arcs) : Prop :=
  taxa E = X ∧ (graph E).IsAcyclic ∧
    (∃ r : vertices E, (graph E).roots = {r} ∧ IsLSA E r X r) ∧
    (∀ x ∈ X, (parents E x).card = 1) ∧
    ∀ v ∈ vertices E, (parents E v).card = 1 → (children E v).card ≠ 1

/-- A recoverable binary network on `X`. The root has out-degree two, and every non-root
vertex has degree pair (in, out) equal to `(1, 0)`, `(1, 2)` or `(2, 1)`.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§§2.2–2.3)][vanIerselEtAl2017Binets]. -/
def BinaryOn (X : Finset ℕ) (E : Arcs) : Prop :=
  taxa E = X ∧ ∃ r : vertices E, IsNetwork (graph E) r ∧ IsLSA E r X r

/-- A recoverable binary network on `X` with at most one reticulation per block of the
underlying undirected graph. Reticulations are determined by in-degree in the full network.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§§2.1–2.2)][vanIerselEtAl2017Binets]. -/
def LevelOneOn (X : Finset ℕ) (E : Arcs) : Prop :=
  BinaryOn X E ∧ ∀ S, (graph E).toSimpleGraphInclusive.IsBlockSet S →
    {v ∈ S | IsReticulation (graph E) v}.Subsingleton

/-- The two directed graphs have the same taxa and an adjacency isomorphism fixing them.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§2.2)][vanIerselEtAl2017Binets]. -/
def SameNetwork (E F : Arcs) : Prop :=
  taxa E = taxa F ∧ ∃ f : (graph E).Adj ≃r (graph F).Adj,
    ∀ x : vertices E, x.val ∈ taxa E → (f x).val = x.val

open Classical in
/-- The arcs on paths from vertex `v` to labels in `Y`, before suppression.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§2.3, subnet)][vanIerselEtAl2017Binets]. -/
noncomputable def pathArcs (E : Arcs) (v : ℕ) (Y : Finset ℕ) : Arcs :=
  let reach := ReflTransGen (fun i j => (i, j) ∈ E)
  E.filter fun e => reach v e.1 ∧ ∃ y ∈ Y, reach e.2 y

/-- `E` displays `F` if restriction to the taxa of `F` gives `F` up to isomorphism.
Start at their lowest stable ancestor and splice out vertices of in- and out-degree one
until none remain. The arc sets coalesce parallel arcs at every step.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§2.3, subnet and display)][vanIerselEtAl2017Binets]. -/
def Displays (E F : Arcs) : Prop :=
  taxa F ⊆ taxa E ∧ ∃ r v : vertices E, r ∈ (graph E).roots ∧ IsLSA E r (taxa F) v ∧
    ∃ K : Arcs, ReflTransGen (fun G H => ∃ x, suppress G x = H) (pathArcs E v.val (taxa F)) K ∧
      (∀ x ∈ vertices K, (parents K x).card = 1 → (children K x).card ≠ 1) ∧ SameNetwork K F

/-- All presentations of the two-leaf restrictions of `E`, allowing arbitrary internal names.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§2.3, the collection of displayed binets)][vanIerselEtAl2017Binets]. -/
def displayedBinets (E : Arcs) : Set Arcs := {F | (taxa F).card = 2 ∧ Displays E F}

/-! ## Binary level-1 input -/

/-- `(x, y, false)` denotes the tree and `(x, y, true)` the reticulate binet with `y` below
its reticulation. Use `Valid` on sets of these codes. -/
abbrev Binet := ℕ × ℕ × Bool

/-- The unordered leaf pair of a code. -/
def pair (b : Binet) : Finset ℕ := {b.1, b.2.1}

/-- Only distinct labels, with the tree pair in increasing order to avoid double counting. -/
def Valid (B : Finset Binet) : Prop :=
  ∀ b ∈ B, b.1 ≠ b.2.1 ∧ (b.2.2 = false → b.1 < b.2.1)

/-- The three shapes as actual arc sets. Internal names start just above the larger taxon.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§2.3 and Fig. 2)][vanIerselEtAl2017Binets]. -/
def shape (b : Binet) : Arcs :=
  let (x, y, reticulate) := b
  let r := max x y + 1
  if reticulate then {(r, r + 1), (r, r + 2), (r + 1, x), (r + 1, r + 2), (r + 2, y)}
  else {(r, x), (r, y)}

/-- The combined leaf set of the collection. -/
def leafSet (B : Finset Binet) : Finset ℕ := B.biUnion pair

/-- At most one binet on each unordered pair. -/
def Thin (B : Finset Binet) : Prop := Set.InjOn pair B

/-- Exactly one binet on every distinct pair of the combined leaf set. -/
def Dense (B : Finset Binet) : Prop :=
  Thin B ∧ ∀ x ∈ leafSet B, ∀ y ∈ leafSet B, x ≠ y → ∃ b ∈ B, pair b = {x, y}

/-- The arcs of the collection digraph. Trees contribute both orientations, reticulate
binets just the direction towards the leaf below the reticulation.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§4, p. 6)][vanIerselEtAl2017Binets]. -/
def Arc (B : Finset Binet) (x y : ℕ) : Prop :=
  (min x y, max x y, false) ∈ B ∨ (x, y, true) ∈ B

/-- A nonempty bipartition of the combined leaf set with at least one sink side (types I
and II together), or with every crossing arc bidirected (type III).

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§4, p. 6)][vanIerselEtAl2017Binets]. -/
def TypedSplit (B : Finset Binet) (A C : Finset ℕ) : Prop :=
  MLSupertree.IsSplit (leafSet B) s(A, C) ∧
    ((∀ x ∈ A, ∀ y ∈ C, ¬ Arc B x y) ∨ (∀ x ∈ A, ∀ y ∈ C, ¬ Arc B y x) ∨
      (∀ x ∈ A, ∀ y ∈ C, Arc B x y ↔ Arc B y x))

/-- Retain just those binets with both labels in `A`. -/
def restrict (B : Finset Binet) (A : Finset ℕ) : Finset Binet :=
  B.filter fun b => pair b ⊆ A

end Domains.Biology.Phylogenetics.Binets
