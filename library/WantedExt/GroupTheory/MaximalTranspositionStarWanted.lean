/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Order.Minimal

namespace WantedExt.GroupTheory.MaximalTranspositionStarWanted

/-- **Maximal families of transpositions with a common letter.** Let $X$ be a finite set with at
least three elements and let $S_X$ be its symmetric group. For distinct $i$ and $j$ in $X$, write
$(i\,j)$ for the transposition exchanging $i$ and $j$ and fixing every other element. A set $T$
of transpositions of $X$ is maximal under inclusion among the sets satisfying $xy \ne yx$ and
$xyx \notin T$ for every pair of distinct $x, y \in T$ if and only if
$T = \{(i\,j) : j \in X,\ j \ne i\}$ for some $i \in X$.

Source: Jon McCammond, The Exceptional Symmetry, arXiv:1412.1855v1 (2014), §1, proof of
Lemma 1, p. 2. -/
public theorem_wanted maximal_transposition_star (X : Type*) [DecidableEq X] [Fintype X]
    (hcard : 3 ≤ Fintype.card X) (T : Set (Equiv.Perm X)) :
    Maximal (fun S : Set (Equiv.Perm X) =>
      (∀ σ ∈ S, σ.IsSwap) ∧
      ∀ x y, x ∈ S → y ∈ S → x ≠ y → x * y ≠ y * x ∧ x * y * x ∉ S) T
      ↔ ∃ i : X, T = { σ | ∃ j : X, j ≠ i ∧ σ = Equiv.swap i j }

end WantedExt.GroupTheory.MaximalTranspositionStarWanted
