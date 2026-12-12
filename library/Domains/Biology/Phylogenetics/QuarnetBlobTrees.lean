/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TriangleFreeQuarnets
public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
import Mathlib.Data.Finset.Sort

/-!
# Canonical blobtrees and their cycle expansions

An unrooted blobtree is stored by its nontrivial splits, oriented away from taxon zero.
Its internal vertices are the corresponding clusters plus the top cluster. Cycle
expansions record a circular order of incident branches and one reticulation branch.
This is the split/branch representation of a triangle-free level-1 network, rather
than a presentation with arbitrary names for its internal vertices.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9 and Steps A1–B3.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.QuarnetPuzzling

open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

/-- The `n+1` labels of the full network, with label zero used to store one side
of each split without duplicated complements.

Derived here using the same anchored-side convention as the existing tree-space model.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9c. -/
abbrev Taxon (n : ℕ) := Fin (n + 1)

/-- An unrooted phylogenetic tree, possibly unresolved, via its compatible nontrivial
splits. Labels are fixed and the trivial splits are implicit.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>,
“Constructing Candidate Blobtrees.” -/
structure BlobTree (n : ℕ) where
  splits : Finset (Finset (Taxon n))
  thick : ∀ A ∈ splits, IsThick n A
  compatible : ∀ A ∈ splits, ∀ B ∈ splits, Compatible A B

/-- The star tree, whose internal split set is empty.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A2. -/
def star (n : ℕ) : BlobTree n := ⟨∅, by simp, by simp⟩

/-- The downward clusters of the tree from taxon zero, including the top cluster
and the singletons other than zero. Each cluster corresponds to the edge entering it.

Derived here from the split representation by restoring the trivial splits.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9c and Step B1. -/
def clusters {n : ℕ} (T : BlobTree n) : Finset (Finset (Taxon n)) :=
  let U : Finset (Taxon n) := Finset.univ.erase 0
  insert U (T.splits ∪ U.image (fun x => {x}))

/-- The incident branches at the internal vertex with cluster `C`, expressed as
blocks of leaf labels. These are its immediate child clusters and the outside block.

Derived here in the anchored hierarchy representation.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B1, Fig. 10. -/
noncomputable def blocksAt {n : ℕ} (T : BlobTree n) (C : Finset (Taxon n)) :
    Finset (Finset (Taxon n)) := by
  classical
  exact insert Cᶜ ((clusters T).filter fun B => B ⊂ C ∧
    ¬ ∃ D ∈ clusters T, B ⊂ D ∧ D ⊂ C)

/-- The high-degree vertices of a blobtree: clusters with four or more incident branches.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithm 3 and Fig. 10. -/
noncomputable def highVertices {n : ℕ} (T : BlobTree n) : Finset (Finset (Taxon n)) :=
  (clusters T).filter fun C => 4 ≤ (blocksAt T C).card

/-- Contract a specified set of internal edges by removing their splits.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Algorithm 2. -/
def contract {n : ℕ} (T : BlobTree n) (removed : Finset (Finset (Taxon n))) : BlobTree n where
  splits := T.splits \ removed
  thick A h := T.thick A (Finset.mem_sdiff.mp h).1
  compatible A hA B hB := T.compatible A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1

/-- Contracting all internal edges leaves no nontrivial split.

Derived here by taking the difference of the split set from itself.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3; endpoint correction. -/
theorem contract_all_splits {n : ℕ} (T : BlobTree n) : (contract T T.splits).splits = ∅ := by
  simp [contract]

/-- All prefixes of the internal edge order, including the whole list, give the
candidate trees. In particular a complete contraction to the star is included.

Derived here: the extra endpoint is needed when the source network is a single cycle;
the printed Algorithm 2 with only `|X|-3` trees omits it.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Algorithm 2. -/
def candidateTrees {n : ℕ} (T : BlobTree n)
    (ranked : List (Finset (Taxon n))) : List (BlobTree n) :=
  (List.range (ranked.length + 1)).map (fun k => contract T (ranked.take k).toFinset)

/-- When the rank list consists of all internal edges, the sequence contains a
candidate with empty split set.

Derived here by using the longest prefix of the rank list.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3; endpoint correction. -/
theorem candidateTrees_contains_star {n : ℕ} (T : BlobTree n)
    (ranked : List (Finset (Taxon n))) (h : ranked.toFinset = T.splits) :
    ∃ U ∈ candidateTrees T ranked, U.splits = ∅ := by
  refine ⟨contract T (ranked.take ranked.length).toFinset, ?_, ?_⟩
  · unfold candidateTrees
    exact List.mem_map.mpr ⟨ranked.length, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
  · simpa only [List.take_length, h] using contract_all_splits T

/-- A cycle expansion stores all cyclic adjacency pairs of incident blocks and the
one block below its reticulation. Adjacencies forget starting point and direction.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B3, Fig. 10. -/
structure Decoration (n : ℕ) where
  pairs : Finset (Finset (Finset (Taxon n)))
  below : Finset (Taxon n)

/-- A decoration is on a branch partition when its order visits every block once
and its reticulation block belongs to the partition.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Steps B2–B3. -/
def Decoration.ValidOn {n : ℕ} (D : Decoration n) (P : Finset (Finset (Taxon n))) : Prop :=
  D.below ∈ P ∧ ∃ order : List (Finset (Taxon n)),
    order.Nodup ∧ order.toFinset = P ∧ cyclicPairs order = D.pairs

/-- A proposed root is either on a tree edge (indexed by its downward cluster)
or on a cycle at an already expanded vertex.

Derived here to express the possible locations after expanding the blobtree.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B3. -/
inductive RootSite (n : ℕ) where
  | edge (C : Finset (Taxon n))
  | cycle (C : Finset (Taxon n))

/-- Which proposed root sites are on the allowed side of a reticulation. The root
cannot lie past its below branch or on the attachment edge of that branch. A root
on the same cycle can orient the two paths toward the reticulation.

Derived here by reading the descendant components of the decorated blobtree.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B3. -/
def permitsRoot {n : ℕ} (C B : Finset (Taxon n)) : RootSite n → Prop
  | .edge E => if B = Cᶜ then E ⊂ C else ¬ E ⊆ B
  | .cycle D => D = C ∨ if B = Cᶜ then D ⊂ C else ¬ D ⊆ B

/-- A partial expansion is rootable if one site is permitted by every installed
reticulation. A cycle site must already have been installed.

Derived here from the common root-side condition in the branch representation.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B3, Algorithm 3. -/
def IsRootable {n : ℕ} (T : BlobTree n) (D : Finset (Taxon n) → Option (Decoration n)) : Prop :=
  ∃ r : RootSite n, (match r with
    | .edge C => C ∈ clusters T
    | .cycle C => (D C).isSome) ∧
    ∀ C d, D C = some d → permitsRoot C d.below r

/-- A triangle-free level-1 semi-directed network in split/branch coordinates.
The underlying blobtree expands every vertex of degree at least four into exactly
one undirected cycle whose two reticulation edges point to its marked branch.
Degree-three vertices remain tree vertices, and a compatible root site exists.

Derived here: label-preserving network identity means equality of the split set,
cyclic adjacency sets, and reticulation marks, not of arbitrary internal names.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9 and Algorithm 3. -/
structure Network (n : ℕ) where
  tree : BlobTree n
  decoration : Finset (Taxon n) → Option (Decoration n)
  present : ∀ C, (decoration C).isSome ↔ C ∈ highVertices tree
  valid : ∀ C d, decoration C = some d → d.ValidOn (blocksAt tree C)
  rootable : IsRootable tree decoration

end Domains.Biology.Phylogenetics.QuarnetPuzzling
