/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SackinIndex
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Minimum Sackin and total cophenetic indices of binary trees (wanted statement)

Among binary trees having `n` leaves, the smallest Sackin index (adding up the leaf depths) and
the smallest total cophenetic index (adding up, over every two distinct leaves, the depth of the
deepest vertex above both) satisfy recurrences that split `n` into `⌈n / 2⌉` and `⌊n / 2⌋`;
solved along the binary expansion of `n`, they give both minima in closed form.

The trees are the rooted tree representatives `RootedTreeRep` of
`library/Domains/Biology/Phylogenetics/SackinIndex.lean`, restricted to those whose vertices all
have zero or two children, and the Sackin index is `sackinIndex` there; the statement says on
`RootedTreeRep` itself that every vertex has zero or two children. Binary trees of other types are
`RootedBinaryTree`, in `library/MathlibExt/Combinatorics/Enumerative/RootedBinaryTreeCount.lean`, on
which `minimum_collessIndex` of this topic is stated, and the binary trees of the clade size
metaconcept, `IsBinary` and `BinaryTreeShape` on its own rooted trees; neither carries
`sackinIndex`. Two functions meet `S`: `mergeSortComparisonBound`, in
`library/CSLibExt/Algorithms/Lean/Sort/MergeSharpBound.lean`, has the same halving split with
`n - 1` in place of `n`, so that `S n = mergeSortComparisonBound n + n - 1`, and
`HuffmanTree.weightedPathLength`, in `library/CSLibExt/Algorithms/Lean/Greedy/Huffman.lean`, equals
the sum of the leaf depths when every leaf has weight `1`.

The statement writes the total cophenetic index out on the same representatives as `sackinIndex`,
finding the vertices above a leaf through graph distances from the root. Its value on a tree is also
the sum of `(κ v).choose 2` over its internal vertices `v` except the root, where `κ v` counts the
leaves below `v`. The clade size metaconcept, in
`library/Domains/Biology/Phylogenetics/CladeSizeMetaconcept.lean`, sums a function of these counts
over all the internal vertices, the root included, of rooted trees of another type, so it gives the
index only after subtracting `n.choose 2`. The lowest common ancestors `IsLowestCommonAncestor`, for
CSLib's Euler-tour trees, and `lcaCluster`, for systems of clusters, belong to other kinds of trees.
-/

@[expose] public section

set_option autoImplicit false

open WantedExt.Biology.SackinIndexWanted

namespace WantedExt.Biology.MinimumTotalCopheneticIndexWanted

/-- **Minimum Sackin and total cophenetic indices of binary trees.** In a finite rooted tree that
is binary, every vertex has either no children, as a leaf, or exactly two. A vertex's depth counts
the edges between it and the root, and a vertex $v$ lies above two vertices when $v$ is on the path
from the root to each of them. For such a tree, the Sackin index is the total of all leaf depths,
and the total cophenetic index $\Phi$ adds up, for every two distinct leaves, the depth of the
deepest vertex above both, their lowest common ancestor. For $n \ge 1$ let $S_n$ and $\Phi_n$ be
the smallest Sackin index and the smallest total cophenetic index among binary trees having $n$
leaves, and write $n = 2^{q_1} + 2^{q_2} + \dots + 2^{q_s}$ with $0 \le q_1 < q_2 < \dots < q_s$,
where $q_s = \lfloor \log_2 n \rfloor$. Then:

1. for every $n \ge 1$, some binary tree having $n$ leaves attains each of the two minima;
2. $S_1 = \Phi_1 = 0$ and, whenever $n \ge 2$,
   $S_n = S_{\lceil n/2 \rceil} + S_{\lfloor n/2 \rfloor} + n$ and
   $\Phi_n = \Phi_{\lceil n/2 \rceil} + \Phi_{\lfloor n/2 \rfloor} + \binom{\lceil n/2 \rceil}{2}
   + \binom{\lfloor n/2 \rfloor}{2}$;
3. $S_n = (q_s + 2)\,n - 2^{q_s + 1}$ and
   $\Phi_n = \binom{n}{2} - s\,n - \sum_{i=1}^{s} 2^{q_i - 1} (q_i - 2i)$;
4. $\Phi_3 = 1$, and, for every $k \ge 0$, $S_{2^k} = k\,2^k$ and
   $\Phi_{2^k} = \binom{2^k}{2} - 2^k - 2^{k-1} (k - 2)$.

Source: [T. M. Coronado, A. Mir and F. Rosselló, *Explicit solution of divide-and-conquer dividing
by a half recurrences with polynomial independent term* (§2, the main theorem, and §3, Examples 2
and 8)][coronado2021explicit]. The recurrence for $\Phi_n$ is from [A. Mir, F. Rosselló and
L. Rotger, *A new balance index for phylogenetic trees* (§3, Definition 1, and §4, Lemma
14)][mir2012balance], which the source cites for it, and the closed form of $S_n$ is, in another
form, [M. Fischer, *Extremal values of the Sackin tree balance index* (§3.1.2, Theorem
2)][fischer2020sackin]. The sources do not state the values $\Phi_3 = 1$ and $\Phi_{2^k}$ of part 4;
they are the closed form of part 3 at $n = 3$ and at $n = 2^k$. The value $S_{2^k} = k\,2^k$ is in
[M. Fischer, *Extremal values of the Sackin tree balance index* (§3.1.2, Theorem
2)][fischer2020sackin]. -/
theorem_wanted minimum_total_cophenetic_index
    (IsBinary : RootedTreeRep → Prop)
    (hIsBinary : ∀ T : RootedTreeRep, IsBinary T ↔
      ∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2)
    (cophenetic : RootedTreeRep → ℕ)
    (hcophenetic : ∀ T : RootedTreeRep, cophenetic T =
      ∑ p ∈ (leaves T ×ˢ leaves T).filter (fun p => p.1 < p.2),
        (Finset.univ.filter fun v =>
          T.graph.dist T.root v + T.graph.dist v p.1 = T.graph.dist T.root p.1 ∧
          T.graph.dist T.root v + T.graph.dist v p.2 = T.graph.dist T.root p.2).sup (depth T))
    (S Φ : ℕ → ℕ)
    (hS : ∀ n, S n = sInf {x | ∃ T : RootedTreeRep, IsBinary T ∧ (leaves T).card = n ∧
      x = sackinIndex.1 (Quotient.mk rootedTreeSetoid T)})
    (hΦ : ∀ n, Φ n = sInf {x | ∃ T : RootedTreeRep, IsBinary T ∧ (leaves T).card = n ∧
      x = cophenetic T}) :
    (∀ n, 1 ≤ n →
      (∃ T : RootedTreeRep, IsBinary T ∧ (leaves T).card = n ∧
        sackinIndex.1 (Quotient.mk rootedTreeSetoid T) = S n) ∧
      ∃ T : RootedTreeRep, IsBinary T ∧ (leaves T).card = n ∧ cophenetic T = Φ n) ∧
    S 1 = 0 ∧ Φ 1 = 0 ∧
    (∀ n, 2 ≤ n →
      S n = S ((n + 1) / 2) + S (n / 2) + n ∧
      Φ n = Φ ((n + 1) / 2) + Φ (n / 2) + ((n + 1) / 2).choose 2 + (n / 2).choose 2) ∧
    (∀ (n s : ℕ) (q : ℕ → ℕ), 1 ≤ s → (∀ i j, 1 ≤ i → i < j → j ≤ s → q i < q j) →
      n = ∑ j ∈ Finset.Icc 1 s, 2 ^ q j →
      (S n : ℤ) = ((q s : ℤ) + 2) * n - 2 ^ (q s + 1) ∧
      (Φ n : ℚ) = (n.choose 2 : ℚ) - s * n -
        ∑ i ∈ Finset.Icc 1 s, (2 : ℚ) ^ ((q i : ℤ) - 1) * ((q i : ℚ) - 2 * i)) ∧
    Φ 3 = 1 ∧
    ∀ k : ℕ, S (2 ^ k) = k * 2 ^ k ∧
      (Φ (2 ^ k) : ℚ) = ((Nat.choose (2 ^ k) 2 : ℕ) : ℚ) - 2 ^ k -
        (2 : ℚ) ^ ((k : ℤ) - 1) * ((k : ℚ) - 2)

end WantedExt.Biology.MinimumTotalCopheneticIndexWanted
