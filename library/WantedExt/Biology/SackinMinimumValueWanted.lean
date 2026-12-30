/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SackinIndex
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Bounds.Defs

/-! # Minimum Sackin index of a binary tree

The least Sackin index among the rooted binary trees with $n \ge 1$ leaves is $n(k+1) - 2^k$,
where $k = \lceil \log_2 n \rceil$, stated as a target for the Sackin index
`WantedExt.Biology.SackinIndexWanted.sackinIndex` of `Domains.Biology.Phylogenetics.SackinIndex`.

## References

* [M. Fischer, *Extremal values of the Sackin tree balance index* (§3.1, Theorem 2,
  p. 12)][fischer2020sackin]
-/

public section

namespace Domains.Biology.Phylogenetics.SackinMinimum

open WantedExt.Biology.SackinIndexWanted

/-- **Minimum Sackin index of a binary tree.** Let $n \ge 1$ and $k = \lceil \log_2 n \rceil$
(`Nat.clog 2 n`). Here a rooted binary tree is a finite rooted tree representative
`T : RootedTreeRep`, in which no vertex has exactly one child, with at most two children at every
vertex; its leaves are its vertices without children. Its Sackin index $\mathcal S(T)$, the sum of
the depths of its leaves, is `sackinIndex` of its root-preserving isomorphism class. Then, among
the rooted binary trees $T$ whose number of leaves is $n$, the least Sackin index, as an integer,
is
$$\min_T \mathcal S(T) = n(k+1) - 2^k.$$

Part 3 of the compound target
`WantedExt.Biology.MinimumTotalCopheneticIndexWanted.minimum_total_cophenetic_index` of another
page states this minimum in the form
$(\lfloor \log_2 n \rfloor + 2)\,n - 2^{\lfloor \log_2 n \rfloor + 1}$; this declaration states it
on its own.

Source: [M. Fischer, *Extremal values of the Sackin tree balance index* (§3.1, Theorem 2, its
last sentence, p. 12)][fischer2020sackin]. -/
theorem_wanted isLeast_sackinIndex_binary {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {s : ℤ | ∃ T : RootedTreeRep, (leaves T).card = n ∧
        (∀ v, (children T.graph T.root v).card ≤ 2) ∧
        s = (sackinIndex.1 (Quotient.mk rootedTreeSetoid T) : ℤ)}
      ((n : ℤ) * (Nat.clog 2 n + 1) - 2 ^ Nat.clog 2 n)

end Domains.Biology.Phylogenetics.SackinMinimum
