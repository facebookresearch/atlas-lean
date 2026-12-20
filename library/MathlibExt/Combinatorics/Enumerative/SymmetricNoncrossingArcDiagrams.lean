/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NoncrossingPartition.Basic
public import Mathlib.Data.Fin.Rev

/-!
# Symmetric arc diagrams of noncrossing partitions

A noncrossing partition `P` of `{0, …, n - 1}` (`NoncrossingPartition n`) is drawn as an arc
diagram on `n` nodes by joining consecutive points of each block by an arc. Two families of
such diagrams model RNA secondary structures (Gil and Lopez 2023):

* the diagrams in which every node lies on at most one arc (`IsMatching`: blocks of at most
  two points) and no arc joins adjacent nodes (`SeparatesAdjacent`): the simple RNA secondary
  structures of Waterman (1978);
* the diagrams in which no arc joins adjacent nodes, while arcs that do not nest may share an
  endpoint: the noncrossing partitions with no block containing two consecutive points, the
  arc diagrams of Motzkin type.

A diagram is symmetric (`IsSymmetric`) when it equals its mirror image, the partition obtained
by replacing each point `i` by `n - 1 - i` in every block. This file defines the four counts
of these diagrams and of their symmetric elements on `n` nodes. The arc diagrams of the same
paper whose arcs may cross, with crossings and of Bell type, are in
`MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagrams`; the noncrossing ones among them are
the two families above.

## Main definitions

* `NoncrossingPartition.IsMatching`, `NoncrossingPartition.SeparatesAdjacent`,
  `NoncrossingPartition.IsSymmetric`.
* `NoncrossingPartition.secondaryStructureCount` (`S_n`),
  `NoncrossingPartition.symmetricSecondaryStructureCount` (`R_n`),
  `NoncrossingPartition.motzkinDiagramCount` (`M_n`),
  `NoncrossingPartition.symmetricMotzkinDiagramCount` (`L_n`).

## References

* J. B. Gil and L. E. Lopez, *Enumeration of symmetric arc diagrams*, Involve 16(1) (2023),
  107–126, Sections 1, 2 and 4.
* M. S. Waterman, *Secondary structure of single-stranded nucleic acids*, Studies in
  Foundations and Combinatorics, Adv. Math. Suppl. Stud. 1 (1978), 167–212.
-/

@[expose] public section

open Finset

namespace NoncrossingPartition

variable {n : ℕ}

/-- **Diagram with at most one arc at each node.** A noncrossing partition $P$ of
$\{0, \dots, n - 1\}$ is a matching when each block of $P$ has at most two points; its arc
diagram then has every node on at most one arc, and its arcs are its two-point blocks
(Waterman, *Adv. Math. Suppl. Stud.* 1 (1978); Gil and Lopez, *Involve* 16(1) (2023),
Section 2). -/
def IsMatching (P : NoncrossingPartition n) : Prop :=
  ∀ i : Fin n, (P.block i).card ≤ 2

/-- **No arc between adjacent nodes.** A noncrossing partition $P$ of $\{0, \dots, n - 1\}$
separates adjacent points when no block of $P$ contains two consecutive points $i$ and $i + 1$;
in its arc diagram no arc joins adjacent nodes (Gil and Lopez, *Involve* 16(1) (2023),
Sections 1, 2 and 4). -/
def SeparatesAdjacent (P : NoncrossingPartition n) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = i + 1 → j ∉ P.block i

/-- **Symmetric diagram.** A noncrossing partition $P$ of $\{0, \dots, n - 1\}$ is symmetric
when it equals its mirror image, the partition obtained by replacing each point $i$ by
$n - 1 - i$ in every block: $j$ lies in the block of $i$ if and only if $n - 1 - j$ lies in the
block of $n - 1 - i$ (Gil and Lopez, *Involve* 16(1) (2023), Section 1: a self-complementary
partition). -/
def IsSymmetric (P : NoncrossingPartition n) : Prop :=
  ∀ i j : Fin n, j ∈ P.block i ↔ j.rev ∈ P.block i.rev

instance (P : NoncrossingPartition n) : Decidable P.IsMatching := by
  unfold IsMatching; infer_instance

instance (P : NoncrossingPartition n) : Decidable P.SeparatesAdjacent := by
  unfold SeparatesAdjacent; infer_instance

instance (P : NoncrossingPartition n) : Decidable P.IsSymmetric := by
  unfold IsSymmetric; infer_instance

/-- **Number of simple RNA secondary structures.** $S_n$ is the number of noncrossing arc
diagrams on $n$ nodes in which every node lies on at most one arc and no arc joins adjacent
nodes: the noncrossing partitions of $\{0, \dots, n - 1\}$ into blocks of at most two points,
none of which contains two consecutive points (Waterman, *Adv. Math. Suppl. Stud.* 1 (1978);
Gil and Lopez, *Involve* 16(1) (2023), Section 2). -/
def secondaryStructureCount (n : ℕ) : ℕ :=
  #{P : NoncrossingPartition n | P.IsMatching ∧ P.SeparatesAdjacent}

/-- **Number of symmetric simple RNA secondary structures.** $R_n$ is the number of simple RNA
secondary structures on $n$ nodes, counted by `secondaryStructureCount`, that equal their mirror
image (Gil and Lopez, *Involve* 16(1) (2023), Section 2). -/
def symmetricSecondaryStructureCount (n : ℕ) : ℕ :=
  #{P : NoncrossingPartition n | P.IsMatching ∧ P.SeparatesAdjacent ∧ P.IsSymmetric}

/-- **Number of arc diagrams of Motzkin type.** $M_n$ is the number of noncrossing partitions
of $\{0, \dots, n - 1\}$ none of whose blocks contains two consecutive points: the noncrossing
arc diagrams on $n$ nodes with no arc joining adjacent nodes, in which arcs that do not nest
may share an endpoint (Gil and Lopez, *Involve* 16(1) (2023), Section 4). -/
def motzkinDiagramCount (n : ℕ) : ℕ :=
  #{P : NoncrossingPartition n | P.SeparatesAdjacent}

/-- **Number of symmetric arc diagrams of Motzkin type.** $L_n$ is the number of arc diagrams of
Motzkin type on $n$ nodes, counted by `motzkinDiagramCount`, that equal their mirror image
(Gil and Lopez, *Involve* 16(1) (2023), Section 4). -/
def symmetricMotzkinDiagramCount (n : ℕ) : ℕ :=
  #{P : NoncrossingPartition n | P.SeparatesAdjacent ∧ P.IsSymmetric}

end NoncrossingPartition
