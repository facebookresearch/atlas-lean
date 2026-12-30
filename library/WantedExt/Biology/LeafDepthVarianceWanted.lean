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
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extremal trees for the variance of leaf depths (wanted statement)

The spread of the leaf depths of a rooted tree, measured by their variance, is largest exactly on
the comb, vanishes exactly when every leaf sits at the same depth, and among binary trees is
smallest on the maximally balanced tree for every number of leaves from `1` to `183` but not at
`184`, and only for a proportion of leaf numbers that tends to `0`.

The trees are the rooted tree representatives `RootedTreeRep` of
`library/Domains/Biology/Phylogenetics/SackinIndex.lean`, whose condition `noUnary` is the
absence of vertices with exactly one child, with their `children`, `leaves` and `depth`; the
Sackin index in the variance is `sackinIndex` there. The library has rooted trees of other types
for the notions the statement spells out on `RootedTreeRep`:

* binary trees: `RootedBinaryTree`, in
  `library/MathlibExt/Combinatorics/Enumerative/RootedBinaryTreeCount.lean`; `IsBinary` and
  `BinaryTreeShape` of the clade size metaconcept, in
  `library/Domains/Biology/Phylogenetics/CladeSizeMetaconcept.lean`, which also defines a
  `cladeSize` on its own rooted trees; and `IsBinary` of the tree balance axioms, defined as
  `HasArities (fun n => n = 0 ∨ n = 2)` on the tree drawings `TreeDrawing` (with `Trees` the
  drawings having no vertex with exactly one child), in
  `library/WantedExt/Biology/TreeBalanceAxiomsWanted.lean`, which also counts leaves with
  `leafCount` and builds the comb `caterpillar` and the fully balanced trees `fullyBalanced`;
* combs: `Digraph.caterpillar`, in `library/MathlibExt/Combinatorics/Digraph/Caterpillar.lean`,
  a rooted digraph used with the leaf depth metaconcept of
  `library/Domains/Biology/Phylogenetics/LeafDepthMetaconcept.lean`; `IsCaterpillar` on plane
  trees, in `library/WantedExt/Biology/QuadraticCollessIndexWanted.lean`; `IsCaterpillar` on
  `BinaryTree Unit`, in `library/Domains/Biology/Epidemiology/TransmissionTreeCount.lean`; the
  caterpillar species trees `caterpillar : ℕ → BinaryTree Unit`, in
  `library/Domains/Biology/PopulationGenetics/Coalescent/LodgepoleHistories.lean`; and the
  `caterpillar` above;
* all leaves at one depth: `AllLeavesAtDepth` on `PlaneTree` and on `RootedBinaryTree`, in
  `library/MathlibExt/Combinatorics/Enumerative/CollessIndex.lean`;
* maximally balanced trees: `maximallyBalanced`, a plane tree built in
  `library/WantedExt/Biology/MinimumCollessIndexWanted.lean`.

None of these is stated on `RootedTreeRep` or carries `sackinIndex`, so none of them can be reused
here. The library defines no variance of the leaf depths of a given tree. Its nearest variance is
`tipVariance`, with the mean `tipMean`, in `library/WantedExt/Biology/SpeciationCountsWanted.lean`:
the variance of the depth of a tip chosen uniformly in a random tree on `BinaryTree ℕ`, drawn under
the conditioned Yule law. That is an expectation over random trees, equal to the expected variance
of the leaf depths plus the variance of the mean leaf depth, so it cannot stand for the variance of
one tree. The nearest statements are about the leaf depth metaconcept: for the functions they allow,
the caterpillar is its unique maximizer (`caterpillar_uniquely_maximizes_leafDepthMetaconcept`, in
`library/WantedExt/Biology/CaterpillarLeafDepthMetaconceptWanted.lean`) and the star tree its
minimizer (`starTree_minimizes_leafDepthMetaconcept`, in
`library/Domains/Biology/Phylogenetics/StarTreeLeafDepthMetaconcept.lean`). The leaf depth
metaconcept adds up a function of the depths; it gives both sums that enter the variance, but not
the variance itself, which is no such sum. So the statement says on `RootedTreeRep`, by graph
distances from the root, what a binary tree, a comb, the number of leaves below a vertex and a
maximally balanced tree are.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open WantedExt.Biology.SackinIndexWanted

namespace WantedExt.Biology.LeafDepthVarianceWanted

/-- **Extremal trees for the variance of leaf depths.** The trees here are finite rooted trees,
unlabelled and with unordered children, in which no vertex has exactly one child. The depth
$\delta_T(x)$ of a leaf $x$ of a tree $T$ counts the edges between the root and $x$. For a tree
$T$ with $n$ leaves, its Sackin index is $S(T) = \sum_x \delta_T(x)$, and the variance of its
leaf depths is

$$V(T) = \frac{1}{n} \sum_x \delta_T(x)^2 - \Big(\frac{S(T)}{n}\Big)^2.$$

A tree is binary when each vertex has zero or two children. A comb is a binary tree in which
every vertex with children has a leaf among them. A binary tree is maximally balanced when, at
each vertex with children, the numbers of leaves lying below its two children differ by at most
$1$. Then:

1. for every $n \ge 1$ there is a comb with $n$ leaves, and every tree $T$ with $n$ leaves has
   $V(T) \le \frac{(n-1)(n-2)(n^2+3n-6)}{12 n^2}$, with equality exactly when $T$ is a comb;
2. every tree $T$ has $V(T) \ge 0$, with equality exactly when all leaves of $T$ have one and the
   same depth, and for every $n \ge 1$ some tree with $n$ leaves has $V = 0$;
3. for every $n \ge 1$ some binary tree having $n$ leaves is maximally balanced; when
   $n \le 183$, every maximally balanced tree having $n$ leaves takes a value of $V$ at most the
   value on any binary tree having $n$ leaves; every maximally balanced tree having $184$ leaves
   has $V = 126/529$; and some binary tree having $184$ leaves, $174$ of them at depth $8$, $9$
   at depth $7$ and $1$ at depth $2$, has $V = 8055/33856$, less than $V$ of every maximally
   balanced tree having $184$ leaves;
4. the proportion of the integers $n$ with $2 \le n \le 2^m$ for which the least value of $V$
   among binary trees having $n$ leaves is attained by the maximally balanced ones tends to $0$
   as $m \to \infty$.

Source: [T. M. Coronado, A. Mir, F. Rosselló and L. Rotger, *On Sackin's original proposal: the
variance of the leaves' depths as a phylogenetic balance index* (Notations; Results, Eq. (3),
Example 1, Theorem 1 and the paragraph after it, the assertion for at most $183$ leaves with the
tree of Fig. 2, and Theorem 3; Methods, Definition 1, Remark 3 and
Proposition 5)][coronado2020sackin], except the clauses that a comb, a tree with $V = 0$ and a
maximally balanced tree having $n$ leaves exist for every $n \ge 1$, which are derived here, as is
the exact value $8055/33856$ of $V$ on the tree of Fig. 2, computed from its leaf depths (the source
gives about $0.2379$). -/
theorem_wanted extremal_trees_for_leaf_depth_variance
    (V : RootedTreeRep → ℚ)
    (hV : ∀ T : RootedTreeRep, V T =
      (∑ x ∈ leaves T, (depth T x : ℚ) ^ 2) / (leaves T).card -
        ((sackinIndex.1 (Quotient.mk rootedTreeSetoid T) : ℚ) / (leaves T).card) ^ 2)
    (Vmax : ℕ → ℚ)
    (hVmax : ∀ n : ℕ, Vmax n =
      ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) ^ 2 + 3 * n - 6) / (12 * (n : ℚ) ^ 2))
    (IsBinary : RootedTreeRep → Prop)
    (hIsBinary : ∀ T : RootedTreeRep, IsBinary T ↔
      ∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2)
    (IsComb : RootedTreeRep → Prop)
    (hIsComb : ∀ T : RootedTreeRep, IsComb T ↔ IsBinary T ∧
      ∀ v, (children T.graph T.root v).Nonempty →
        ∃ w ∈ children T.graph T.root v, w ∈ leaves T)
    (cladeSize : (T : RootedTreeRep) → Fin T.vertexCount → ℕ)
    (hcladeSize : ∀ (T : RootedTreeRep) (v : Fin T.vertexCount), cladeSize T v =
      ((leaves T).filter fun x =>
        T.graph.dist T.root v + T.graph.dist v x = T.graph.dist T.root x).card)
    (IsMaximallyBalanced : RootedTreeRep → Prop)
    (hIsMaximallyBalanced : ∀ T : RootedTreeRep, IsMaximallyBalanced T ↔ IsBinary T ∧
      ∀ v, ∀ a ∈ children T.graph T.root v, ∀ b ∈ children T.graph T.root v,
        cladeSize T a ≤ cladeSize T b + 1)
    (BalancedIsLeast : ℕ → Prop)
    (hBalancedIsLeast : ∀ n : ℕ, BalancedIsLeast n ↔
      ∀ B T : RootedTreeRep, IsMaximallyBalanced B → IsBinary T →
        (leaves B).card = n → (leaves T).card = n → V B ≤ V T) :
    (∀ n : ℕ, 1 ≤ n → ∃ T : RootedTreeRep, IsComb T ∧ (leaves T).card = n) ∧
    (∀ T : RootedTreeRep, V T ≤ Vmax (leaves T).card) ∧
    (∀ T : RootedTreeRep, V T = Vmax (leaves T).card ↔ IsComb T) ∧
    (∀ T : RootedTreeRep, 0 ≤ V T) ∧
    (∀ T : RootedTreeRep, V T = 0 ↔ ∀ x ∈ leaves T, ∀ y ∈ leaves T, depth T x = depth T y) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ T : RootedTreeRep, (leaves T).card = n ∧ V T = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ B : RootedTreeRep, IsMaximallyBalanced B ∧ (leaves B).card = n) ∧
    (∀ n : ℕ, n ≤ 183 → BalancedIsLeast n) ∧
    (∀ B : RootedTreeRep, IsMaximallyBalanced B → (leaves B).card = 184 → V B = 126 / 529) ∧
    (∃ T : RootedTreeRep, IsBinary T ∧ (leaves T).card = 184 ∧
      ((leaves T).filter fun x => depth T x = 8).card = 174 ∧
      ((leaves T).filter fun x => depth T x = 7).card = 9 ∧
      ((leaves T).filter fun x => depth T x = 2).card = 1 ∧
      V T = 8055 / 33856 ∧
      ∀ B : RootedTreeRep, IsMaximallyBalanced B → (leaves B).card = 184 → V T < V B) ∧
    Tendsto (fun m : ℕ =>
        ({n : ℕ | 2 ≤ n ∧ n ≤ 2 ^ m ∧ BalancedIsLeast n}.ncard : ℝ) / (2 ^ m - 1))
      atTop (𝓝 0)

end WantedExt.Biology.LeafDepthVarianceWanted
