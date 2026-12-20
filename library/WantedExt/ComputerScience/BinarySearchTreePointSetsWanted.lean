/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Fin

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The access sequence as integer points, with one-based keys and times. -/
def pointSet {n : ℕ} (requests : List (Fin n)) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i : Fin requests.length =>
    (((requests.get i).val : ℤ) + 1, (i.val : ℤ) + 1)

/-- The distinct touched keys at each time, embedded in the integer plane. -/
def touchedSet {n : ℕ} (touches : List (Finset (Fin n))) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i : Fin touches.length =>
    (touches.get i).image fun key => ((key.val : ℤ) + 1, (i.val : ℤ) + 1)

/-- Per-access touched sets retaining the root-starting walk witnesses of `Access`. -/
def TouchTrace {n : ℕ} (start : Tree n) :
    List (Fin n) → List (List Primitive) → Tree n → List (Finset (Fin n)) → Prop
  | [], [], finish, [] => finish = start
  | key :: requests, ops :: plan, finish, touched :: touches =>
      ∃ (mid : Tree n) (s t : Cursor n) (visits : List (Fin n)),
        s.parents = [] ∧ s.tree = start.tree ∧ Walk ops s t visits ∧
          key ∈ visits ∧ t.tree = mid.tree ∧ touched = visits.toFinset ∧
          TouchTrace mid requests plan finish touches
  | _, _, _, _ => False

/-- **Point set of an access sequence and touched set of a BST execution.**
For requests `X = (x₁, …, xₘ)` on `n > 0` keys, the point set is
`P(X) = {(xₜ, t) | 1 ≤ t ≤ m}` in the integer plane, with keys horizontal and time vertical.
Every execution in `Serves` has a trace of its legal root-starting accesses, each visiting
its request and using the permitted edge moves and rotations. If `Tₜ` is the set of distinct
keys visited in access `t`, the touched set is `{(a, t) | 1 ≤ t ≤ m, a ∈ Tₜ}` and contains
`P(X)`. Its cardinality equals `∑ₜ |Tₜ|`, the execution cost in the distinct-touch model.
The `operationCost` parameter of `Serves` counts primitive operations plus one per request;
it can differ from this distinct-touch cost when keys are revisited. Both keys and times
are relabeled from zero-based indices by adding one; `Tree n` supplies `n > 0`.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
theorem_wanted pointSet_touchedSet {n : ℕ} (start finish : Tree n)
    (requests : List (Fin n)) (plan : List (List Primitive)) (operationCost : ℕ)
    (hserves : Serves start requests plan finish operationCost) :
    ∃ touches : List (Finset (Fin n)),
      TouchTrace start requests plan finish touches ∧ touches.length = requests.length ∧
      (∀ p : ℤ × ℤ, p ∈ pointSet requests ↔
        ∃ i : Fin requests.length,
          p = ((requests[i].val : ℤ) + 1, (i.val : ℤ) + 1)) ∧
      (∀ p : ℤ × ℤ, p ∈ touchedSet touches ↔
        ∃ i : Fin touches.length, ∃ key : Fin n,
          key ∈ touches[i] ∧ p = ((key.val : ℤ) + 1, (i.val : ℤ) + 1)) ∧
      pointSet requests ⊆ touchedSet touches ∧
      (touchedSet touches).card = (touches.map Finset.card).sum

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
