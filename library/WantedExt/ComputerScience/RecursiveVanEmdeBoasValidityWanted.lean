/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoas
public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoasPredecessor

/-!
# Validity invariant of recursive van Emde Boas trees

The correctness of the functional operations on `RecursiveVanEmdeBoas`, stated through the
representation invariant `RecursiveVanEmdeBoas.Valid`: the empty tree is valid, legal insertions
and deletions preserve validity and update the represented set, and on valid trees the cached
minimum, `RecursiveVanEmdeBoas.successor` and `RecursiveVanEmdeBoas.predecessor` answer
correctly.

## References

* [E. D. Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*, 6.046J Design and
  Analysis of Algorithms, lecture notes (pp. 4–5)][demaine2015lecture4veb]
* [E. D. Demaine, *Lecture 11*, 6.851 Advanced Data Structures, scribe notes
  (§11.3, p. 102; §11.4, pp. 103–104; Theorem 33)][demaine2012advancedds]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  3rd edition (§20.3)][cormen2009clrs3] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoas

/-- **Validity invariant of recursive van Emde Boas trees.** For trees of depth `d`, with keys
in `Fin (universeSize d)` where $u_d = 2^{2^d}$, and with $S$ the represented set `contents`
(the keys that `member` accepts: no key for the empty tree, the two cached extrema of a leaf,
and, for a node, whose depth $d$ is at least $1$ and whose clusters have depth $d - 1$, the
cached minimum together with each key $h u_{d-1} + \ell$ for which $\ell$ is represented in
cluster $h$), validity is `RecursiveVanEmdeBoas.Valid`: the empty tree is valid;
a leaf is valid when its cached minimum is at most its cached maximum; a node is valid when its
summary and every cluster are valid, the summary represents exactly the indices of the nonempty
clusters, every key represented through a cluster is strictly greater than the cached minimum
and at most the cached maximum, and the cached maximum equals the cached minimum or is
represented in its own cluster. For every depth:

1. the empty tree is valid;
2. for a valid tree representing $S$ and a key $x \notin S$, `insert x` returns a valid tree
   representing $S \cup \{x\}$;
3. for a valid tree representing $S$ and a key $x \in S$, `delete x` returns a valid tree
   representing $S \setminus \{x\}$;
4. on a valid tree, the cached minimum `min?` is `none` exactly when $S$ is empty, and is
   `some y` exactly when $y$ is the least element of $S$;
5. on a valid tree and for every key $x$, `successor` returns `some y` exactly when $y$ is the
   least element of $S$ strictly greater than $x$, and `none` exactly when no element of $S$ is
   strictly greater than $x$;
6. on a valid tree and for every key $x$, `predecessor` returns `some y` exactly when $y$ is the
   greatest element of $S$ strictly less than $x$, and `none` exactly when no element of $S$ is
   strictly less than $x$.

Clauses 4 to 6 include the empty tree, whose represented set is empty, so there the minimum,
every successor and every predecessor are `none`; they also include depth `0`, where every
nonempty tree is a leaf.

Source: the structure, whose minimum is kept out of the clusters while its maximum, when it
differs from the minimum, is also kept in its cluster, and its insertion, deletion and successor
algorithms are modelled on
[E. D. Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*, 6.046J Design and Analysis
of Algorithms, lecture notes (the sections on maintaining the minimum and maximum and on not
storing the minimum recursively, with SUCCESSOR, p. 4; INSERT lines 1–10 and DELETE lines 1–15,
p. 5)][demaine2015lecture4veb]. The
dynamic set problem with insertion, deletion, strict successor and strict predecessor, and the
same structure with its four operations, are described in [E. D. Demaine, *Lecture 11*, 6.851
Advanced Data Structures, scribe notes (§11.3, p. 102; §11.4, pp. 103–104)][demaine2012advancedds];
its Theorem 33 (p. 104), on the running time of these operations, is not part of this statement.
[T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
3rd edition (§20.3)][cormen2009clrs3] (not read; unverified). Neither set of notes proves the
correctness of the operations; the formulation through `Valid` is this statement's own. -/
theorem_wanted valid_invariant :
    (∀ d : Nat, (RecursiveVanEmdeBoas.empty : RecursiveVanEmdeBoas d).Valid) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d) (x : Fin (universeSize d)),
      t.Valid → x ∉ t.contents →
        (RecursiveVanEmdeBoas.insert x t).Valid ∧
          (RecursiveVanEmdeBoas.insert x t).contents = Insert.insert x t.contents) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d) (x : Fin (universeSize d)),
      t.Valid → x ∈ t.contents →
        (RecursiveVanEmdeBoas.delete x t).Valid ∧
          (RecursiveVanEmdeBoas.delete x t).contents = t.contents.erase x) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d), t.Valid →
      (t.min? = none ↔ t.contents = ∅) ∧
      ∀ y, t.min? = some y ↔ y ∈ t.contents ∧ ∀ z ∈ t.contents, y ≤ z) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d) (x : Fin (universeSize d)), t.Valid →
      (t.successor x = none ↔ ∀ z ∈ t.contents, z ≤ x) ∧
      ∀ y, t.successor x = some y ↔
        y ∈ t.contents ∧ x < y ∧ ∀ z ∈ t.contents, x < z → y ≤ z) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d) (x : Fin (universeSize d)), t.Valid →
      (t.predecessor x = none ↔ ∀ z ∈ t.contents, x ≤ z) ∧
      ∀ y, t.predecessor x = some y ↔
        y ∈ t.contents ∧ y < x ∧ ∀ z ∈ t.contents, z < x → z ≤ y)

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoas
