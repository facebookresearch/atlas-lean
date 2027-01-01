/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.WilberInterleave

/-! # Wilber's first lower bound -/

@[expose] public section

namespace WantedExt.ComputerScience.WilberFirstBoundWanted

open Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Wilber's first lower bound.** In the formulation attributed to Wilber and to
Demaine, Harmon, Iacono and Pătraşcu, fix a reference tree and an arbitrary initial tree,
both strict binary search trees containing all `n > 0` keys. For every finite request list
`X` on these keys (allowing repetitions), any legal plan from the initial tree to any final
tree has cost `c` satisfying `IB(X) ≤ 2c + 2n`. Here `IB(X)` is the interleave bound for the
fixed reference tree and `c` counts one unit per request plus the number of pointer moves
and rotations. This is the lower bound `IB(X) / 2 - n` on the offline minimum from the
initial tree, with no rounding in the division or subtraction. Keys of `Fin n` represent
`1, …, n` by `i ↦ i.val + 1`.

Sources: Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
SIAM Journal on Computing 18(1) (1989); FOCS (1986) (not read; unverified).
Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu, *Dynamic Optimality—Almost*,
SIAM Journal on Computing 37(1) (2007); FOCS (2004) (not read; unverified). -/
theorem_wanted wilber_first_bound {n : ℕ} (reference start : Tree n)
    (requests : List (Fin n)) {plan : List (List Primitive)} {finish : Tree n} {cost : ℕ}
    (h : Serves start requests plan finish cost) :
    (interleave_bound reference).1 requests ≤ 2 * cost + 2 * n

end WantedExt.ComputerScience.WilberFirstBoundWanted
