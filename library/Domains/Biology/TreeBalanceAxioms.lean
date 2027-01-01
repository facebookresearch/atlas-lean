/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.W.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-!
# Balance and imbalance index axioms for rooted tree shapes

The balance and imbalance predicates for nonnegative statistics of rooted tree shapes: caterpillars
are the extremal trees at every leaf count and fully balanced binary trees the opposite extremes
at every power-of-two leaf count.

## Main definitions

- `WantedExt.Biology.TreeBalanceAxiomsWanted.balanceAndImbalanceIndices` : the balance and
  imbalance predicates.

The declarations keep the full names under which they were stated with the wanted definition, so
their pages stay linked.

## References

- M. Fischer, L. Herbst, S. Kersting, L. Kühn and K. Wicke, *Tree Balance Indices: A
  Comprehensive Survey* (2023), Section 3.1.
-/

@[expose] public section

namespace WantedExt.Biology.TreeBalanceAxiomsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

/-- Finite rooted tree drawings, with each vertex's children indexed by its arity.
There are no leaf labels or edge lengths. -/
abbrev TreeDrawing := WType (fun n : ℕ => Fin n)

/-- Every vertex has an arity allowed by `p`. -/
def HasArities (p : ℕ → Prop) : TreeDrawing → Prop
  | .mk n children => p n ∧ ∀ i, HasArities p (children i)

/-- Binary drawings have zero or two children at every vertex. -/
def IsBinary (T : TreeDrawing) : Prop := HasArities (fun n => n = 0 ∨ n = 2) T

/-- Drawings without unary vertices; `binaryOnly = true` restricts to binary trees. -/
def Trees (binaryOnly : Bool) :=
  {T : TreeDrawing // HasArities
    (fun n => n ≠ 1 ∧ (binaryOnly = true → n = 0 ∨ n = 2)) T}

/-- Rooted shape isomorphism matches children by a bijection at every vertex. -/
inductive SameShape : TreeDrawing → TreeDrawing → Prop
  /-- The child bijection preserves each child's rooted shape. -/
  | node {n m : ℕ} (children : Fin n → TreeDrawing) (children' : Fin m → TreeDrawing)
      (e : Fin n ≃ Fin m) (h : ∀ i, SameShape (children i) (children' (e i))) :
      SameShape (.mk n children) (.mk m children')

/-- A nonnegative statistic on the selected domain, invariant under unordered shape isomorphism. -/
structure ShapeStatistic (binaryOnly : Bool) where
  /-- The statistic evaluated on a drawing. -/
  value : Trees binaryOnly → ℝ≥0
  /-- Changing the ordering of children does not change the statistic. -/
  invariant : ∀ S T, SameShape S.val T.val → value S = value T

/-- Number of leaves, counting a vertex with no children as one leaf. -/
def leafCount : TreeDrawing → ℕ
  | .mk n children => if n = 0 then 1 else ∑ i, leafCount (children i)

/-- View an existing unlabelled binary drawing as an arbitrary rooted drawing. -/
def ofBinary : PlaneTree Unit → TreeDrawing
  | .leaf _ => .mk 0 Fin.elim0
  | .node l r => .mk 2 (fun i => if i = 0 then ofBinary l else ofBinary r)

theorem ofBinary_hasArities (p : ℕ → Prop) (h0 : p 0) (h2 : p 2)
    (T : PlaneTree Unit) : HasArities p (ofBinary T) := by
  induction T with
  | leaf a => exact ⟨h0, fun i => Fin.elim0 i⟩
  | node l r hl hr =>
      refine ⟨h2, fun i => ?_⟩
      dsimp only
      split <;> assumption

/-- Binary trees lie in either statistic domain. -/
def inDomain (binaryOnly : Bool) (T : PlaneTree Unit) : Trees binaryOnly :=
  ⟨ofBinary T, ofBinary_hasArities _ ⟨by decide, fun _ => Or.inl rfl⟩
    ⟨by decide, fun _ => Or.inr rfl⟩ T⟩

/-- The caterpillar with `n` leaves for `n ≥ 1`; `n = 1` is a single vertex.
For `n ≥ 2`, successive leaf attachments give exactly one cherry. -/
def caterpillar (binaryOnly : Bool) (n : ℕ) : Trees binaryOnly :=
  inDomain binaryOnly (Nat.rec (.leaf ()) (fun _ T => .node (.leaf ()) T) (n - 1))

/-- The fully balanced binary tree of height `h`, with all `2 ^ h` leaves at depth `h`. -/
def fullyBalanced (binaryOnly : Bool) (h : ℕ) : Trees binaryOnly :=
  inDomain binaryOnly (Nat.rec (.leaf ()) (fun _ T => .node T T) h)

/-- All trees in the statistic's domain with the prescribed number of leaves. -/
def withLeaves (binaryOnly : Bool) (n : ℕ) : Set (Trees binaryOnly) :=
  {T | leafCount T.val = n}

/-- Binary trees with the prescribed number of leaves, in either statistic domain. -/
def binaryWithLeaves (binaryOnly : Bool) (n : ℕ) : Set (Trees binaryOnly) :=
  {T | IsBinary T.val ∧ leafCount T.val = n}

/-- An attained minimum whose equality cases all have the same unordered rooted shape. -/
def UniqueMinOn {binaryOnly : Bool} (t : ShapeStatistic binaryOnly)
    (S : Set (Trees binaryOnly)) (T : Trees binaryOnly) : Prop :=
  T ∈ S ∧ IsMinOn t.value S T ∧
    ∀ U ∈ S, t.value U = t.value T → SameShape U.val T.val

/-- An attained maximum whose equality cases all have the same unordered rooted shape. -/
def UniqueMaxOn {binaryOnly : Bool} (t : ShapeStatistic binaryOnly)
    (S : Set (Trees binaryOnly)) (T : Trees binaryOnly) : Prop :=
  T ∈ S ∧ IsMaxOn t.value S T ∧
    ∀ U ∈ S, t.value U = t.value T → SameShape U.val T.val

/-- The balance and imbalance predicates for nonnegative rooted tree shape statistics.
The first predicate holds exactly when caterpillars uniquely minimize the statistic at every
positive leaf count and fully balanced trees uniquely maximize it among binary trees at every
power-of-two leaf count. The second predicate reverses both extremal directions.

`binaryOnly = false` gives the arbitrary-tree domain without unary vertices;
`binaryOnly = true` gives the binary-tree domain. In both cases, the fully balanced comparison
is restricted to binary trees. Uniqueness is up to unordered rooted shape isomorphism.
The single-vertex cases `n = 1` and `h = 0` are included; no star-tree extremum or fully balanced
extremum at other leaf counts is required.

Source: M. Fischer, L. Herbst, S. Kersting, L. Kühn and K. Wicke,
"Tree Balance Indices: A Comprehensive Survey", Springer (2023),
https://doi.org/10.1007/978-3-031-39800-1; arXiv:2109.12281,
Section 3.1, Definitions 2 and 3. -/
public def balanceAndImbalanceIndices (binaryOnly : Bool) :
    {indices : (ShapeStatistic binaryOnly → Prop) × (ShapeStatistic binaryOnly → Prop) //
      ∀ t : ShapeStatistic binaryOnly,
        (indices.1 t ↔
          (∀ n : ℕ, 1 ≤ n →
            UniqueMinOn t (withLeaves binaryOnly n) (caterpillar binaryOnly n)) ∧
          (∀ h : ℕ,
            UniqueMaxOn t (binaryWithLeaves binaryOnly (2 ^ h))
              (fullyBalanced binaryOnly h))) ∧
        (indices.2 t ↔
          (∀ n : ℕ, 1 ≤ n →
            UniqueMaxOn t (withLeaves binaryOnly n) (caterpillar binaryOnly n)) ∧
          (∀ h : ℕ,
            UniqueMinOn t (binaryWithLeaves binaryOnly (2 ^ h))
              (fullyBalanced binaryOnly h)))} :=
  ⟨(fun t =>
      (∀ n : ℕ, 1 ≤ n →
        UniqueMinOn t (withLeaves binaryOnly n) (caterpillar binaryOnly n)) ∧
      (∀ h : ℕ,
        UniqueMaxOn t (binaryWithLeaves binaryOnly (2 ^ h)) (fullyBalanced binaryOnly h)),
    fun t =>
      (∀ n : ℕ, 1 ≤ n →
        UniqueMaxOn t (withLeaves binaryOnly n) (caterpillar binaryOnly n)) ∧
      (∀ h : ℕ,
        UniqueMinOn t (binaryWithLeaves binaryOnly (2 ^ h)) (fullyBalanced binaryOnly h))),
    fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

end WantedExt.Biology.TreeBalanceAxiomsWanted
