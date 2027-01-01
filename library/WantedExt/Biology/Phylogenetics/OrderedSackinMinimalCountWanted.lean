/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Number of ordered binary trees minimizing the Sackin index
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MajorMinorSubtreeSums
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

/-- **Number of ordered binary trees minimizing the Sackin index.** An ordered binary tree is a
rooted binary tree in which the two children of each inner vertex are ordered as a left and a
right child; with unlabelled leaves these are the trees `PlaneTree Unit`, and two of them are the
same exactly when they are equal. For $n \ge 2$ and $k = \lceil \log_2 n \rceil$, the number of
ordered binary trees with $n$ leaves whose Sackin index (`PlaneTree.sackinIndex`) is minimal
among ordered binary trees with $n$ leaves is $\binom{2^{k-1}}{n - 2^{k-1}}$.

Source: [M. Fischer, *Extremal values of the Sackin tree balance index*][fischer2020sackin],
§2, p. 5 (rooted ordered trees), and §4.3, Theorem 7, p. 23. -/
public theorem_wanted nat_card_sackinMinimizers_eq_choose {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {t : PlaneTree Unit // t.leaves.card = n ∧ Minimizes sackinIndex t} =
      (2 ^ (Nat.clog 2 n - 1)).choose (n - 2 ^ (Nat.clog 2 n - 1))

end MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree
