/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied
public import WantedExt.ComputerScience.BinarySearchTreePointSetsWanted
public import Mathlib.Data.Finset.Image

/-!
# Touched sets of binary search tree executions are arborally satisfied

The touched set of every legal execution in the binary search tree access model, read in the
real plane, is an arborally satisfied superset of the access sequence.

## References

* [E. D. Demaine, D. Harmon, J. Iacono, D. Kane and M. Pătraşcu, *The Geometry of Binary
  Search Trees* (§2.2, Definition 2.4 and Lemma 2.1)][demaine2009geometry]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Touched sets of BST executions are arborally satisfied.**
Let `start` and `finish` be strict binary search trees containing every key of `Fin n` (so
`n > 0`), let `requests` be a list of `m` keys, `plan` a list of operation lists, and `touches`
a list of key sets with `TouchTrace start requests plan finish touches`. Write `xᵢ` for
`requests[i]` and `Tᵢ` for the `i`-th entry of `touches`. The trace gives one operation list
and one key set per request: for each `i < m`, access `i` starts at the root of the current
tree, walks by its operation list using moves to a child or to the parent and rotations,
visits `xᵢ`, and hands its resulting tree to the next access, and `Tᵢ` is the set of distinct
keys it visits; the tree after the last access is `finish`. Then the touched set
`{(a + 1, i + 1) | i < m, a ∈ Tᵢ}`, embedded from `ℤ²` into `ℝ²`, is an arborally satisfied
superset of the access sequence: every two of its points that differ in both coordinates have
a point of the set, other than both, in their closed axis-parallel rectangle; it contains the
point `(xᵢ + 1, i + 1)` for every `i < m`; its key coordinates lie in `{1, …, n}`; and its time
coordinates lie in `{1, …, m}`. Keys and times are relabeled from zero-based indices by adding
one. The empty access sequence is included: its touched set is empty.

Source: [E. D. Demaine, D. Harmon, J. Iacono, D. Kane and M. Pătraşcu, *The Geometry of Binary
Search Trees* (§2.2, Definition 2.4 and Lemma 2.1)][demaine2009geometry], for arboral
satisfaction of the touched set of an execution in the source's model, where each access
replaces one subtree containing the root and the requested key by a tree on the same nodes
(§2.1, Definitions 2.1 and 2.2). The source does not prove the statement for the pointer walks of
`TouchTrace`. The containment of the access points and the coordinate ranges follow from
Definition 2.2 and the coordinate convention of §2.2 of the same source.
-/
theorem_wanted isArborallySatisfiedSuperset_touchedSet {n : ℕ} (start finish : Tree n)
    (requests : List (Fin n)) (plan : List (List Primitive))
    (touches : List (Finset (Fin n)))
    (htrace : TouchTrace start requests plan finish touches) :
    IsArborallySatisfiedSuperset requests
      ((touchedSet touches).image fun p : ℤ × ℤ => ((p.1 : ℝ), (p.2 : ℝ)))

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
