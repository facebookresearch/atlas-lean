/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.MECWordRAM
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

/-! # Near-cographs and level-1 explanations of orthology graphs -/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.LevelOneOrthology

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (LeafLabelled inDegree)
open Digraph.SecondNeighborhood (outDegree)
open Cslib.Computability.Machines.MECWordRAM

variable {X : Type*} {m n : ℕ}

def IsNearCograph (G : SimpleGraph X) : Prop :=
  Nat.card X = 1 ∨ ∃ v : X, ¬(SimpleGraph.pathGraph 4).IsIndContained (G.induce {v}ᶜ)

def IsModule (G : SimpleGraph X) (M : Set X) : Prop :=
  ∀ v ∉ M, ∀ x ∈ M, ∀ y ∈ M, G.Adj v x ↔ G.Adj v y

def IsPrimitive (G : SimpleGraph X) : Prop :=
  4 ≤ Nat.card X ∧ ∀ M, IsModule G M → M.Subsingleton ∨ M = Set.univ

def IsStrongModule (G : SimpleGraph X) (M : Set X) : Prop :=
  M.Nonempty ∧ IsModule G M ∧ ∀ S, IsModule G S → Disjoint M S ∨ M ⊆ S ∨ S ⊆ M

-- Prime nodes include the root of the modular decomposition when it is prime.
def IsNontrivialPrime (G : SimpleGraph X) (M : Set X) : Prop :=
  M.Nontrivial ∧ IsStrongModule G M ∧ (G.induce M).Connected ∧ (G.induce M)ᶜ.Connected

def moduleQuotient (G : SimpleGraph X) :
    SimpleGraph {M : Set X // Maximal (fun S => IsStrongModule G S ∧ S ≠ Set.univ) M} :=
  SimpleGraph.fromRel fun A B => ∃ x ∈ A.val, ∃ y ∈ B.val, G.Adj x y

-- Count hybrid vertices, not the sum of their excess in-degrees.
def HasLevel (D : Digraph (Fin m)) (k : ℕ) : Prop :=
  ∀ B, D.toSimpleGraphInclusive.IsBlockSet B →
    ∃ top ∈ B, (∀ v ∈ B, Relation.ReflTransGen D.Adj top v) ∧
      {v ∈ B | v ≠ top ∧ 2 ≤ inDegree D v}.ncard ≤ k

def IsPhylogenetic (D : Digraph (Fin m)) : Prop :=
  ∀ v, inDegree D v ≤ 1 → outDegree D v ≠ 1

def IsLCA (D : Digraph (Fin m)) (x y v : Fin m) : Prop :=
  let reaches := Relation.ReflTransGen D.Adj
  let common := fun u => reaches u x ∧ reaches u y
  common v ∧ ∀ w, common w → reaches v w → w = v

-- LeafLabelled numbers all vertices and identifies the sinks with Fin n. No binary
-- degree restrictions are imposed, and even a hybrid can be a leaf.
structure LevelOneExplanation (G : SimpleGraph (Fin n)) where
  size : ℕ
  net : LeafLabelled size n
  label : {v // outDegree net.val.1 v ≠ 0} → Bool
  acyclic : net.val.1.IsAcyclic
  uniqueRoot : ∀ v, inDegree net.val.1 v = 0 ↔ v = net.val.2.1
  level : HasLevel net.val.1 1
  pairLCA : ∀ x y, ∃! v, IsLCA net.val.1 (net.val.2.2 x) (net.val.2.2 y) v
  explains : ∀ x y, x ≠ y → (G.Adj x y ↔ ∃ v, label v = true ∧
    IsLCA net.val.1 (net.val.2.2 x) (net.val.2.2 y) v.val)

def LevOneEx (G : SimpleGraph (Fin n)) : Prop := Nonempty (LevelOneExplanation G)

-- The input ports supply the number of vertices, row lengths and neighbours by index.
def adjacencyInput (rows : Fin n → Array (Fin n)) : InputField → ℕ → ℕ → ℕ
  | .rowCount, _, _ => n
  | .depth, i, _ => if h : i < n then (rows ⟨i, h⟩).size else 0
  | .row, i, j => if h : i < n then ((rows ⟨i, h⟩)[j]?).map Fin.val |>.getD 0 else 0
  | _, _, _ => 0

-- Output: vertex count, root, arc count, leaf map, one label slot per vertex (ignored
-- at leaves), then the tail and head of each arc. The whole record must fit in the bound.
def WritesExplanation {G : SimpleGraph (Fin n)} (s : Configuration) (bound : ℕ)
    (E : LevelOneExplanation G) : Prop :=
  ∃ arcs : List (Fin E.size × Fin E.size),
    arcs.Nodup ∧ (∀ u v, (u, v) ∈ arcs ↔ E.net.val.1.Adj u v) ∧
    3 + n + E.size + 2 * arcs.length ≤ bound ∧
    s.memory 0 = E.size ∧ s.memory 1 = E.net.val.2.1.val ∧ s.memory 2 = arcs.length ∧
    (∀ x, s.memory (3 + x.val) = (E.net.val.2.2 x).val) ∧
    (∀ v, s.memory (3 + n + v.val.val) = (E.label v).toNat) ∧
    ∀ i : Fin arcs.length,
      let offset := 3 + n + E.size + 2 * i.val
      s.memory offset = (arcs.get i).1.val ∧ s.memory (offset + 1) = (arcs.get i).2.val

def HasLinearAlgorithm : Prop :=
  ∃ (program : List Instruction) (c C : ℕ), 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) (rows : Fin n → Array (Fin n)),
      (∀ i, (rows i).toList.Nodup ∧ ∀ j, j ∈ rows i ↔ G.Adj i j) →
      let L := n + G.edgeSet.ncard
      let range := 2 ^ (Nat.log2 L + c + 1)
      let s := run range program (adjacencyInput rows) (C * L)
      C * L ≤ range ∧ s.halted = true ∧
        ((s.registers 0 = 0 ∧ ¬LevOneEx G) ∨
          (s.registers 0 = 1 ∧ ∃ E : LevelOneExplanation G, WritesExplanation s (C * L) E))

/-- **Near-cograph characterization of level-1 explainable graphs.** For a finite simple graph
`G` on a nonempty set of `n` vertices, numbered from zero, Lindeberg et al. state the following
characterizations and linear-time bound.

An explanation uses a finite DAG with a unique root and the vertices of `G` labelling its sinks
bijectively. Each pair of leaves has a unique lowest common ancestor. Inner vertices carry bits;
distinct leaves are adjacent in `G` exactly when their lowest common ancestor has bit one. At
level one each block of the underlying undirected graph has at most one vertex of in-degree at
least two apart from the block's top ancestor. Write Lev-1-Ex for existence of such an explanation.

A module has uniform adjacency to each outside vertex. Strong modules are nonempty modules that
overlap no module. A non-singleton strong module is prime when its induced graph and complement
are both connected; the whole vertex set is eligible. A primitive graph has at least four vertices
and no proper module of size at least two. A near-cograph is a singleton or becomes induced
four-vertex-path-free on deleting one vertex.

For primitive `G`, Lev-1-Ex is equivalent to being a near-cograph. For general `G` it is equivalent
to each of the following: every nontrivial prime module induces a graph whose quotient by its
maximal proper strong modules is a near-cograph (distinct parts are joined for a cross edge);
every primitive induced subgraph is a near-cograph; there is a phylogenetic level-one explanation
(no vertex of out-degree one and in-degree at most one).

Recognition and construction on yes instances take linear time in `L = n + |E|`. Here this means
one word-RAM program on arbitrary duplicate-free adjacency arrays, with fixed natural constants
`c` and `C > 0`, `⌊log₂ L⌋ + c + 1` bits per word and at most `C * L` steps. Register zero gives
the answer bit. On acceptance memory holds the network counts, root, leaf map, inner labels and
arc list in the first `C * L` addressable words. The machine and encoding are conventions here,
not attributed to the source.

Source: [A. Lindeberg, G. E. Scholz, N. Wieseke and M. Hellmuth, *Orthology and Near-Cographs
in the Context of Phylogenetic Networks* (Definitions 2.2, 2.6, 3.1 and 4.8; Theorems 4.12,
4.19, 4.20, 4.21 and 4.22) (not read; unverified)][lindeberg2025orthology]. -/
public theorem_wanted near_cograph_characterization :
    (∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
      (IsPrimitive G → (LevOneEx G ↔ IsNearCograph G)) ∧
      (LevOneEx G ↔ ∀ M, IsNontrivialPrime G M → IsNearCograph (moduleQuotient (G.induce M))) ∧
      (LevOneEx G ↔ ∀ S, IsPrimitive (G.induce S) → IsNearCograph (G.induce S)) ∧
      (LevOneEx G ↔ ∃ E : LevelOneExplanation G, IsPhylogenetic E.net.val.1)) ∧
    HasLinearAlgorithm

end WantedExt.Biology.Phylogenetics.LevelOneOrthology
