/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.ArborallySatisfied
public import WantedExt.ComputerScience.BinarySearchTreePointSetsWanted

/-!
# Arborally satisfied supersets are realized by offline BST executions

Every arborally satisfied superset of the point set of an access sequence is the touched set of
an offline execution in the pointer access model of `Serves`, from a suitable initial tree, and
its size is the execution's touched-node cost.

## References

* [E. D. Demaine, D. Harmon, J. Iacono, D. Kane and M. Pătraşcu,
  *The Geometry of Binary Search Trees* (§2.3, Lemma 2.2)][demaine2009geometry]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Arborally satisfied supersets are realized by offline BST executions.**
Let `n ≥ 1` and let `requests = (x₁, …, xₘ)` be an access sequence on the keys `Fin n`, read as
`1, …, n` through `k ↦ k + 1`. Let `Y ⊆ ℝ²` be a finite arborally satisfied superset of the
sequence's point set, as in `IsArborallySatisfiedSuperset`: `Y` is arborally satisfied, contains
`(xₜ, t)` for `1 ≤ t ≤ m`, and every point of `Y` has key coordinate in `{1, …, n}` and time
coordinate in `{1, …, m}`. Then there are an initial tree and a final tree, each a strict binary
search tree containing all `n` keys, a plan with one list of pointer operations per request, and
a list of touched sets `T₁, …, Tₘ`, such that:
* the plan serves `requests` from the initial tree to the final tree in the access model of
  `Serves` (each access starts at the root, uses moves to a child or the parent and rotations
  with the parent, and visits its request), for some primitive-operation cost;
* `TouchTrace` holds: `Tₜ` is the set of distinct keys that the pointer visits during access `t`
  of this plan;
* for every time `t` and every key `a`, `a ∈ Tₜ` exactly when `(a, t) ∈ Y`;
* the touched-node cost `∑ₜ |Tₜ|` equals `|Y|`.

The initial tree and the plan may depend on the whole sequence (offline). The statement makes
no claim about the primitive-operation cost that `Serves` records. For `m = 0`, `Y` is empty and
so is the list of touched sets. The hypothesis `n ≥ 1` is the access model's: `Tree n` holds
all `n` keys and requires `0 < n`. Points lie in `ℝ²` as in `IsArborallySatisfiedSuperset`; the
source uses integer points (§2.2).

Source: [E. D. Demaine, D. Harmon, J. Iacono, D. Kane and M. Pătraşcu,
*The Geometry of Binary Search Trees* (§2.3, Lemma 2.2 and its proof)][demaine2009geometry], for
the existence of a BST execution whose geometric view (Definition 2.4, §2.2) is a given
arborally satisfied point set, with the remark after that proof (§2.3) that an execution
executes a sequence exactly when its geometric view contains the sequence's point set. The source
works in a model where each access replaces a subtree containing the root by another tree on the
same nodes, with cost the sum of the sizes of these subtrees (Definitions 2.1 and 2.2, §2.1),
and notes that a pointer model with moves and rotations is equivalent to it up to a constant
factor (§2.1). The source does not prove this pointer-model form, in which the pointer visits
exactly the keys of each replaced subtree and the touched-node cost is `|Y|`. -/
theorem_wanted exists_execution_of_isArborallySatisfiedSuperset {n : ℕ} (hn : 0 < n)
    (requests : List (Fin n)) (Y : Finset (ℝ × ℝ))
    (hY : IsArborallySatisfiedSuperset requests Y) :
    ∃ (start finish : Tree n) (plan : List (List Primitive))
      (touches : List (Finset (Fin n))),
      (∃ operationCost : ℕ, Serves start requests plan finish operationCost) ∧
      TouchTrace start requests plan finish touches ∧
      touches.length = requests.length ∧
      (∀ (i : Fin touches.length) (key : Fin n),
        key ∈ touches[i] ↔ ((key.val : ℝ) + 1, (i.val : ℝ) + 1) ∈ Y) ∧
      (touches.map Finset.card).sum = Y.card

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
