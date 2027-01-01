/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeVectorRepresentation
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Domains.Biology.Phylogenetics.OLAMeasureBound

/-! # HOP rearrangements of tree representations

Two properties of the HOP rearrangement of tree representations stated by Chauve, Colijn and
Zhang: every HOP is a rooted subtree prune and regraft of the trees the representations encode
(their Proposition 1(1)), and the HOP neighbourhood of a tree representation on `n` taxa has size
quadratic in `n` (their Proposition 1(3)).

## References

* [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
  (Section 3.2 and Proposition 1)][chauve2024vector]
-/

@[expose] public section

namespace WantedExt.Biology.TreeVectorRepresentationWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.TreeVectorRepresentation

/-- **Every HOP is a subtree prune and regraft.** Let $s$ and $t$ be planar drawings of rooted
binary phylogenetic trees on the taxa $\{1, \dots, n + 1\}$ such that the vector encoding of $t$
is obtained from that of $s$ by a single HOP. Relabel taxon $i$ as $i - 1$, so that the taxa
become the elements $0, \dots, n$ of `Fin (n + 1)`. Then the relabelled $t$ is obtained from the
relabelled $s$ by one rooted subtree prune and regraft: some nonempty set $A$ of taxa other than
the whole set is a cluster of both trees, the two trees restricted to $A$ have the same clusters,
and so do the two trees restricted to the complement of $A$.

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Proposition 1(1), p. 8)][chauve2024vector]. -/
public theorem_wanted isRSPRStep_of_isHop (n : ℕ) (s t : PlaneTree.On (Finset.Icc 1 (n + 1)))
    (h : IsHop (n + 1) (treeVector (n + 1) s.1) (treeVector (n + 1) t.1)) :
    WantedExt.Biology.OLAMeasureBoundWanted.IsRSPRStep
      (s.1.relabel fun i => Fin.ofNat (n + 1) (i - 1))
      (t.1.relabel fun i => Fin.ofNat (n + 1) (i - 1))

/-- **HOP neighbourhoods have quadratic size.** The number of tree representations adjacent in the
HOP graph to a tree representation on $\{1, \dots, n\}$ is quadratic in $n$: there are real
constants $c > 0$ and $C$ and a natural number $n_0$ such that for every $n \ge n_0$ and every tree
representation $v$ on $\{1, \dots, n\}$, the number $N$ of tree representations adjacent to $v$
satisfies $c n^2 \le N \le C n^2$.

Source: [C. Chauve, C. Colijn and L. Zhang, *A Vector Representation for Phylogenetic Trees*
(Proposition 1(3), p. 8; Section 3.2, p. 7, for the upper bound $O(n^2)$)][chauve2024vector]. -/
public theorem_wanted ncard_neighborSet_hopGraph :
    ∃ c C : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v : {v : List ℕ // IsTreeRep n v},
      c * (n : ℝ) ^ 2 ≤ ((hopGraph n).neighborSet v).ncard ∧
        (((hopGraph n).neighborSet v).ncard : ℝ) ≤ C * (n : ℝ) ^ 2

end WantedExt.Biology.TreeVectorRepresentationWanted
