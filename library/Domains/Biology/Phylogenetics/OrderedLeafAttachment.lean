/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Range
public import Mathlib.Logic.Function.Basic
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Ordered leaf attachment

The taxa are the natural numbers below `n`. The tree type is the quotient by child swaps in
`RootedBinaryTreeCount`. The algorithms work on a drawing or its signed vertex table: each
nonroot vertex stores its parent and its sibling. Subdividing the edge above the root is
allowed. One traversal computes the canonical labels together with the table.

The cost model counts vertex visits, loop iterations and table writes. Each uses boundedly many
word operations, with signed labels as direct addresses and function updates modelling writes
in place. It is not a bound on the evaluator's cost for chains of purely functional updates.

## References

* [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by ordered
  leaf attachment* (§§2.2, 4.1–4.5 and Appendix C.1)][richman2025ola].
-/

public section

namespace Domains.Biology.Phylogenetics.OrderedLeafAttachment

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- The possible sibling labels for leaf `i`: integers strictly between `-i` and `i`.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§2.2, Eq. (1))][richman2025ola]. -/
abbrev Entry (i : ℕ) := ↥(Set.Ioo (-(i : ℤ)) (i : ℤ))

/-- The code space for `n` leaves. Slot `j` stores the entry for leaf `j + 1`, so the
single-leaf tree has an empty code.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§2.2, Eq. (1))][richman2025ola]. -/
abbrev Code (n : ℕ) := (j : Fin (n - 1)) → Entry (j.val + 1)

/-- State of a traversal or an attachment loop. The empty table represents leaf zero alone. -/
structure OLAIndex where
  /-- A nonroot vertex points to its parent and sibling. The root and unused slots have no link. -/
  links : ℤ → Option (ℤ × ℤ) := fun _ => none
  /-- Internal labels recorded on creation, most recent first. -/
  splits : List ℤ := []
  /-- Vertex visits, iterations and writes to the link table so far. -/
  work : ℕ := 0

/-- Put `v` at the root (`none`) or under a given parent beside a given sibling, repairing
that sibling's link as well. Charge each slot written. -/
def recordSiblings (m : OLAIndex) (v : ℤ) (site : Option (ℤ × ℤ)) : OLAIndex :=
  let next := Function.update m.links v site
  match site with
  | none => { m with links := next, work := m.work + 1 }
  | some (p, s) =>
    { m with links := Function.update next s (some (p, v)), work := m.work + 2 }

/-- Visit a subtree, returning its least taxon (founder), signed root label and updated index.
A leaf contributes its own label twice. At a fork take the smaller founder upwards and negate
the larger one to label the fork. Starting from the empty index records all internal labels
and links of the drawing, with one visit per vertex.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.2.1, Algorithm 1)][richman2025ola]. -/
def indexClades : PlaneTree ℕ → OLAIndex → ℕ × ℤ × OLAIndex
  | .leaf i, m => (i, i, { m with work := m.work + 1 })
  | .node l r, m =>
    let (a, x, ml) := indexClades l m
    let (b, y, mr) := indexClades r ml
    let p := -(max a b : ℤ)
    let next := recordSiblings mr x (some (p, y))
    (min a b, p, { next with splits := p :: next.splits, work := next.work + 1 })

/-- Encode a drawing on the first `n` taxa and return its work count. Visit the leaves from
`n - 1` down to `1`. Read each sibling, then move it to its parent's former position; the two
retired slots are never read again. A missing link on malformed input gives the inadmissible
value `i` for leaf `i`, not a choice of valid sibling.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.3, Algorithm 2; §4.5)][richman2025ola]. -/
def encodeOLA (n : ℕ) (t : PlaneTree ℕ) : (Fin (n - 1) → ℤ) × ℕ :=
  let start := (indexClades t {}).2.2
  let (m, word) := (List.finRange (n - 1)).reverse.foldl
    (fun (state : OLAIndex × (Fin (n - 1) → ℤ)) j =>
      let (m, word) := state
      let i := (j.val : ℤ) + 1
      let next := { m with work := m.work + 1 }
      match m.links i with
      | none => (next, Function.update word j i)
      | some (p, s) => (recordSiblings next s (m.links p), Function.update word j s))
    (start, fun _ => 0)
  (word, m.work)

/-- Decode into a vertex table, initially just leaf zero. At step `i`, move `-i` into the
position of the specified vertex, then link that vertex and leaf `i` as children of `-i`.
The resulting index also records the work count.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.4, Algorithm 3; §4.5)][richman2025ola]. -/
def decodeOLA {n : ℕ} (a : Code n) : OLAIndex :=
  (List.finRange (n - 1)).foldl (fun (m : OLAIndex) j =>
    let i := (j.val : ℤ) + 1
    let s := (a j).val
    let next := recordSiblings m (-i) (m.links s)
    let out := recordSiblings next i (some (-i, s))
    { out with splits := -i :: out.splits, work := out.work + 1 }) {}

/-- Keep leaves with labels below `k`. Suppress forks with a single survivor and return
`none` when no leaf survives.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.3, Proposition 8)][richman2025ola]. -/
def restrictLeavesBelow (k : ℕ) : PlaneTree ℕ → Option (PlaneTree ℕ)
  | .leaf i => if i < k then some (.leaf i) else none
  | .node l r =>
    match restrictLeavesBelow k l, restrictLeavesBelow k r with
    | some x, some y => some (.node x y)
    | x, none => x
    | none, y => y

/-- Given the sequence of chosen slots and a fresh admissible draw for each occurrence,
perform the Gibbs updates in time order. Drawing the old value again is allowed.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (Appendix C.1, Theorem 12)][richman2025ola]. -/
def resampleOLA {n t : ℕ} (a : Code n) (s : Fin t → Fin (n - 1))
    (draw : (u : Fin t) → Entry ((s u).val + 1)) : Code n :=
  (List.finRange t).foldl (fun b u => Function.update b (s u) (draw u)) a

/-- The schedule has refreshed every coordinate except possibly the forced first one.
For `n = 2` this holds already at time zero.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (Appendix C.1, proof of Theorem 12)][richman2025ola]. -/
def CoversFreeEntries {n t : ℕ} (s : Fin t → Fin (n - 1)) : Prop :=
  ∀ j : Fin (n - 1), j.val ≠ 0 → ∃ u, s u = j

end Domains.Biology.Phylogenetics.OrderedLeafAttachment
