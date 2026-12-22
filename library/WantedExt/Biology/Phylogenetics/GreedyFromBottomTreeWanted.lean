/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.GreedyFromBottomTree
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# GFB trees minimize concave subtree-size indices

The extremal rooted binary tree shapes for sums `Φ_f` of a function `f` of the clade sizes and for
products `π_c` of the clade sizes shifted by `c`: greedy-from-the-bottom trees for the minimum and
caterpillars for the maximum, the `ŝ`-shape and `Q`-shape statistics among them, the rankings the
products induce, and pairs of trees that two products with different shifts rank oppositely.

## References

* [S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
  (Sections 4.1 and 4.2)][cleary2025gfb]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.GreedyFromBottomTreeWanted

open WantedExt.Biology.CladeSizeMetaconceptWanted
open Domains.Biology.Phylogenetics.GreedyFromBottomTree

/-- **Extremal trees of subtree-size sums and products.** Let $\mathcal{BT}^*_n$ be the set of
shapes of rooted binary trees with $n$ leaves, their classes under root-preserving isomorphisms.
For an internal vertex $v$ of a tree let $n_v$ be the number of leaves below $v$; for a function
$f$ on $[2, \infty)$ and a real number $c$ let $\Phi_f(T) = \sum_v f(n_v)$ and
$\pi_c(T) = \prod_v (n_v + c)$, over the internal vertices $v$ of a tree of shape $T$. A GFB tree is
a binary tree that arises from the forest of its $n$ one-vertex trees by repeatedly joining two
trees with fewest leaves, and a caterpillar with $n$ leaves is a tree isomorphic, by a
root-preserving isomorphism, to the one whose internal vertices form a path from the root, each
with a leaf child and the last one with two.

For every $n \ge 2$:

1. there is a GFB tree with $n$ leaves, and for every function $f$ strictly increasing and strictly
   concave on $[2, \infty)$, the shape of each GFB tree with $n$ leaves is the unique minimizer of
   $\Phi_f$ on $\mathcal{BT}^*_n$: every other shape has a strictly larger value;
2. some shape in $\mathcal{BT}^*_n$ is the shape of a caterpillar, and for every function $f$
   strictly increasing on $[2, \infty)$, the shape of each caterpillar with $n$ leaves is the unique
   maximizer of $\Phi_f$ on $\mathcal{BT}^*_n$;
3. for every real number $c > -2$ and every function $g$ strictly increasing on $(0, \infty)$, the
   shape of each GFB tree with $n$ leaves is the unique minimizer, and the shape of each
   caterpillar with $n$ leaves the unique maximizer, of $g(\pi_c)$ on $\mathcal{BT}^*_n$;
4. the $\widehat{s}$-shape statistic $\sum_v \log_2(n_v - 1)$ and the $Q$-shape statistic
   $\sum_v \log_2 n_v$, the sums $\Phi_f$ for $f(x) = \log_2(x - 1)$ and $f(x) = \log_2 x$, have the
   shape of each GFB tree with $n$ leaves as their unique minimizer and the shape of each
   caterpillar with $n$ leaves as their unique maximizer on $\mathcal{BT}^*_n$;
5. for every real number $c > -2$ and every function $g$ strictly increasing on $(0, \infty)$, there
   is a function $f_c$, strictly increasing and strictly concave on $[2, \infty)$, such that for all
   $T, T' \in \mathcal{BT}^*_n$, $g(\pi_c(T)) \le g(\pi_c(T'))$ exactly when
   $\Phi_{f_c}(T) \le \Phi_{f_c}(T')$.

Moreover, for all distinct real numbers $c_1, c_2 > -2$ there are $n \ge 1$ and shapes
$T, T' \in \mathcal{BT}^*_n$ with $\pi_{c_1}(T) > \pi_{c_1}(T')$ and $\pi_{c_2}(T) < \pi_{c_2}(T')$.

Source: [S. Cleary, M. Fischer and K. St. John, *The GFB Tree and Tree Imbalance Indices*
(Section 2, pp. 2–4; Section 4.1, p. 5; Theorem 4.1, p. 6; Corollary 4.2, p. 9; Theorem 4.3,
p. 10; Corollaries 4.5, 4.6 and 4.7 and Propositions 4.8 and 4.9, pp. 11–12)][cleary2025gfb], where
Corollaries 4.2 and 4.7 are stated for strictly increasing functions on $[2, \infty)$ and the
logarithms of the $\widehat{s}$-shape and $Q$-shape statistics have base $2$ (Definition 2.1, p. 4).
-/
public theorem_wanted greedyFromBottom_minimizes_concave_subtree_size_indices :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      -- 1. Theorem 4.1: GFB trees minimize the sums of strictly increasing, strictly concave `f`.
      ((∃ T : RootedTree n, IsGreedyFromBottom T) ∧
        ∀ f : ℝ → ℝ, StrictMonoOn f (Set.Ici 2) → StrictConcaveOn ℝ (Set.Ici 2) f →
          ∀ q q' : BinaryTreeShape n,
            (∃ T : RootedTree n, treeShape T = q.val ∧ IsGreedyFromBottom T) → q' ≠ q →
            binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q <
              binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q') ∧
      -- 2. Theorem 4.3: caterpillars maximize the sums of strictly increasing `f`.
      ((∃ q : BinaryTreeShape n, ∃ T : RootedTree n, treeShape T = q.val ∧ IsCaterpillar T) ∧
        ∀ f : ℝ → ℝ, StrictMonoOn f (Set.Ici 2) →
          ∀ q q' : BinaryTreeShape n,
            (∃ T : RootedTree n, treeShape T = q.val ∧ IsCaterpillar T) → q' ≠ q →
            binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q' <
              binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q) ∧
      -- 3. Corollaries 4.2, 4.6 and 4.7: the same extremal trees for `g ∘ π_c`.
      (∀ (c : ℝ) (g : ℝ → ℝ), -2 < c → StrictMonoOn g (Set.Ioi 0) →
        ∀ q q' : BinaryTreeShape n, q' ≠ q →
          ((∃ T : RootedTree n, treeShape T = q.val ∧ IsGreedyFromBottom T) →
            g (subtreeSizeProduct (cladeSizeMetaconcept n (by omega)) c q.val) <
              g (subtreeSizeProduct (cladeSizeMetaconcept n (by omega)) c q'.val)) ∧
          ((∃ T : RootedTree n, treeShape T = q.val ∧ IsCaterpillar T) →
            g (subtreeSizeProduct (cladeSizeMetaconcept n (by omega)) c q'.val) <
              g (subtreeSizeProduct (cladeSizeMetaconcept n (by omega)) c q.val))) ∧
      -- 4. Corollary 4.5: the `ŝ`-shape and `Q`-shape statistics.
      (∀ f : ℝ → ℝ, (f = fun x => Real.logb 2 (x - 1)) ∨ (f = fun x => Real.logb 2 x) →
        ∀ q q' : BinaryTreeShape n, q' ≠ q →
          ((∃ T : RootedTree n, treeShape T = q.val ∧ IsGreedyFromBottom T) →
            binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q <
              binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q') ∧
          ((∃ T : RootedTree n, treeShape T = q.val ∧ IsCaterpillar T) →
            binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q' <
              binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q)) ∧
      -- 5. Proposition 4.8: `g ∘ π_c` ranks tree shapes as some concave sum does.
      (∀ (c : ℝ) (g : ℝ → ℝ), -2 < c → StrictMonoOn g (Set.Ioi 0) →
        ∃ f : ℝ → ℝ, StrictMonoOn f (Set.Ici 2) ∧ StrictConcaveOn ℝ (Set.Ici 2) f ∧
          ∀ q q' : BinaryTreeShape n,
            (g (subtreeSizeProduct (cladeSizeMetaconcept n (by omega)) c q.val) ≤
                g (subtreeSizeProduct (cladeSizeMetaconcept n (by omega)) c q'.val) ↔
              binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q ≤
                binaryStatistic (cladeSizeMetaconcept n (by omega)) (fun x => f x) q'))) ∧
    -- 6. Proposition 4.9: products with distinct shifts rank some pair of trees oppositely.
    ∀ c₁ c₂ : ℝ, -2 < c₁ → -2 < c₂ → c₁ ≠ c₂ →
      ∃ (n : ℕ) (hn : 1 ≤ n) (q q' : BinaryTreeShape n),
        subtreeSizeProduct (cladeSizeMetaconcept n hn) c₁ q'.val <
            subtreeSizeProduct (cladeSizeMetaconcept n hn) c₁ q.val ∧
          subtreeSizeProduct (cladeSizeMetaconcept n hn) c₂ q.val <
            subtreeSizeProduct (cladeSizeMetaconcept n hn) c₂ q'.val

end WantedExt.Biology.Phylogenetics.GreedyFromBottomTreeWanted
