/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony

/-!
# Operation count of Sankoff's recursion

`sankoffOpCount` counts the work of tabulating `sankoff` once per subtree for one character.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open FelsensteinPruning Tree

/-- Operation count for bottom-up tabulation of `sankoff` on a rooted binary tree with edge
costs in $\mathbb{N} \cup \{\infty\}$. For a finite state space $S$ of size $k$, a leaf costs
$k$ operations, one write per state (`sankoff_leaf`). An internal node costs the sum of the
child counts plus $k(4k-1)$ operations (`sankoff_node`). For each parent state, each child
minimum uses $k$ cost additions and $k-1$ comparisons, and combining the minima uses one
addition. Each addition or comparison costs one operation. Nothing else is charged.

Only the tree shape and $k$ matter: edge costs are ignored and observed states are not an
argument. The count extends to $k=0$ as zero, with subtraction in the natural numbers.

Source: The exact charges are the convention of the ATLAS page *Operation count of Sankoff's
recursion*. For the bottom-up algorithm the page cites Bielefeld University, *Algorithms for
Phylogenetic Reconstructions*, summer 2019 lecture notes, §5.3, pp. 29–30 (not read; unverified). -/
def sankoffOpCount {L S : Type*} [Fintype S] : Tree L S Cost → ℕ
  | leaf _ => Fintype.card S
  | node _ l _ r =>
    let k := Fintype.card S
    sankoffOpCount l + sankoffOpCount r + k * (4 * k - 1)

end Cslib.Bioinformatics.Phylogenetics.Parsimony
