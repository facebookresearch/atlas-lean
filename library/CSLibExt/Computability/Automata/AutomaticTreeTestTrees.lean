/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order

/-!
# Test trees for the isomorphism of automatic trees

Trees here are partially ordered sets that have a least element, the root, and in which the nodes
below any node form a finite chain; trees are taken up to isomorphism. This module defines trees,
their height and forests, the operations on forests that build the test trees (disjoint unions,
countably many copies, adding a root, and adding new leaves whose parent is the root), the trees
`T[y, z]`, whose root has `C(y, z)` children, all leaves, and, by induction on the level `i`, the
test trees `T^i_c̄` and the trees `U^i_κ` built from two polynomials `p₁` and `p₂`.

Forests and trees are objects of Mathlib's category `PartOrd` of partial orders. A tuple `c̄` of
positive integers is a list; the forests and trees are defined for every list, and the page's
`T^i_c̄` are those with `c̄` of length `d_i = 2n - 2i + 1`. The levels are `i ≥ 2`; the page uses
`2 ≤ i ≤ n`.

## Main definitions

* `IsTree`, `height`, `IsForest`: trees, their height and forests.
* `biguplus`, `uplus`, `omegaCopies`, `addRoot`, `addLeaves`: the disjoint union of a family and
  of two forests, `H^ω`, `r ∘ H` and `(r ∘ F)^{+x}`.
* `pairCode`, `leafTree`: the function `C` and the trees `T[y, z]`.
* `testForest`, `compForest`: the forests `H^i_c̄` and `J^i_κ`.
* `testTree`, `compTree`: the test trees `T^i_c̄` and the trees `U^i_κ`.

## Implementation notes

* Mathlib's `RootedTree` (`Mathlib/Order/SuccPred/Tree.lean`) describes rooted trees by the same
  ancestorship order, bundled as a type with a `SemilatticeInf`, an `OrderBot` (the root), a
  `PredOrder` (the parent) and `IsPredArchimedean`. It is not used: the forests and trees here are
  partial orders built with `Σ`, `⊕` and `WithBot`, and the page defines a tree by a property of its
  order, which `IsTree` states directly, without the infima and parents that a `RootedTree` carries.

## References

* D. Kuske, J. Liu and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, in
  Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010), IEEE
  Computer Society, 2010, pp. 160–169 (not read; unverified); read as arXiv:1001.2086v1, whose
  numbering is used here: Section 3 (p. 5, equation (1)), Section 4 (p. 6) and Section 4.1
  (pp. 8–10, equations (5) and (8)).
-/

public section

namespace Cslib.Automata.AutomaticTreeIsomorphism

/-! ### Trees, height and forests -/

/-- **Trees.** A partial order `V` is a tree when it has a least element, its root, and for every
node `x` the nodes `y ≤ x`, the ancestors of `x`, form a finite chain.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4 (p. 6). -/
def IsTree (V : Type*) [PartialOrder V] : Prop :=
  (∃ r : V, IsBot r) ∧ ∀ x : V, (Set.Iic x).Finite ∧ IsChain (· ≤ ·) (Set.Iic x)

/-- **Trees, unfolded.** A partial order `V` is a tree exactly when it has a least element and for
every node `x` the set `{y : y ≤ x}` is finite and a chain.

Source: derived here, from the definition. -/
theorem isTree_iff {V : Type*} [PartialOrder V] :
    IsTree V ↔ (∃ r : V, IsBot r) ∧ ∀ x : V, (Set.Iic x).Finite ∧ IsChain (· ≤ ·) (Set.Iic x) := by
  rfl

/-- **The height of a tree.** The height of a partial order `V` is the supremum in `ℕ∞`, over the
nodes `x` of `V`, of the number of nodes `y` with `y < x`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4 (p. 6). -/
noncomputable def height (V : Type*) [PartialOrder V] : ℕ∞ :=
  ⨆ x : V, (Set.Iio x).encard

/-- **The height, unfolded.** The height of a partial order `V` is `⨆ x, |{y : y < x}|` in `ℕ∞`.

Source: derived here, from the definition. -/
theorem height_eq (V : Type*) [PartialOrder V] : height V = ⨆ x : V, (Set.Iio x).encard := by
  rfl

/-- **Forests.** A partial order `V` is a forest when it splits into trees: for some family `T` of
trees, `V` is order isomorphic to the disjoint union `Σ i, T i`, in which nodes of different trees
are incomparable.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (p. 8). -/
def IsForest (V : Type) [PartialOrder V] : Prop :=
  ∃ (ι : Type) (T : ι → PartOrd.{0}), (∀ i, IsTree (T i)) ∧ Nonempty (V ≃o Σ i, T i)

/-- **Forests, unfolded.** A partial order `V` is a forest exactly when some family `T` of trees
has `V ≃o Σ i, T i`.

Source: derived here, from the definition. -/
theorem isForest_iff {V : Type} [PartialOrder V] :
    IsForest V ↔
      ∃ (ι : Type) (T : ι → PartOrd.{0}), (∀ i, IsTree (T i)) ∧ Nonempty (V ≃o Σ i, T i) := by
  rfl

/-! ### Operations on forests -/

/-- **Disjoint unions of families.** For a family `F` of partial orders indexed by `ι`, `⊎ F` is
the disjoint union `Σ i, F i`, made of one copy of each member; nodes of different copies are
incomparable.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (p. 8). -/
abbrev biguplus {ι : Type} (F : ι → PartOrd.{0}) : PartOrd.{0} :=
  PartOrd.of (Σ i, F i)

/-- **Disjoint unions of two forests.** For partial orders `H` and `H'`, `H ⊎ H'` is the disjoint
union `H ⊕ H'`, in which nodes of `H` and nodes of `H'` are incomparable.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (p. 8). -/
abbrev uplus (H H' : PartOrd.{0}) : PartOrd.{0} :=
  PartOrd.of (H ⊕ H')

/-- **Countably many copies.** For a partial order `H`, `H^ω` consists of countably infinitely many
disjoint copies of `H`, one for each natural number.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (p. 8). -/
abbrev omegaCopies (H : PartOrd.{0}) : PartOrd.{0} :=
  biguplus fun _ : ℕ ↦ H

/-- **Adding a root.** For a partial order `H`, `r ∘ H` is `H` with a new node `r` added below all
its nodes, as the root.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (p. 8). -/
abbrev addRoot (H : PartOrd.{0}) : PartOrd.{0} :=
  PartOrd.of (WithBot H)

/-- **The one-node tree.** The tree with a single node.

Source: derived here. -/
abbrev oneNode : PartOrd.{0} :=
  PartOrd.of PUnit

/-- **Adding leaves below the root.** For a forest `F` and `x : ℕ`, `(r ∘ F)^{+x}` is the tree
`r ∘ F` with `x` new leaves whose parent is its root `r`, that is `r ∘ (F ⊎ ⊎_{j < x} ●)`, where
`●` is the one-node tree. The page applies `T^{+x}` only to trees `T = r ∘ F`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.2 (p. 10). -/
abbrev addLeaves (F : PartOrd.{0}) (x : ℕ) : PartOrd.{0} :=
  addRoot (uplus F (biguplus fun _ : Fin x ↦ oneNode))

/-! ### The trees `T[y, z]` -/

/-- **The function `C`.** For natural numbers `y` and `z`, `C(y, z) = (y + z)² + 3y + z`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 3 (p. 5), equation (1). -/
def pairCode (y z : ℕ) : ℕ :=
  (y + z) ^ 2 + 3 * y + z

/-- **The function `C`, unfolded.** `C(y, z) = (y + z)² + 3y + z`.

Source: derived here, from the definition. -/
theorem pairCode_def (y z : ℕ) : pairCode y z = (y + z) ^ 2 + 3 * y + z := by
  rfl

/-- **The trees `T[y, z]`.** For natural numbers `y` and `z` (the page takes `y, z ∈ ℕ_+`),
`T[y, z]` is the tree whose root has exactly `C(y, z)` children, all of them leaves, and no other
nodes: `r ∘ ⊎_{j < C(y, z)} ●`, where `●` is the one-node tree. For `y, z ∈ ℕ_+` these children
are its leaves; for `y = z = 0`, where `C(0, 0) = 0`, the tree is its root alone.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.1 (p. 8). -/
abbrev leafTree (y z : ℕ) : PartOrd.{0} :=
  addRoot (biguplus fun _ : Fin (pairCode y z) ↦ oneNode)

/-! ### The forests and trees of level `2` -/

/-- **The point `(c̄, x̄)`.** For `ℓ : ℕ` and lists `c̄` and `x̄` of positive integers, the point of
`ℕ^ℓ` whose coordinates are the entries of `c̄` followed by those of `x̄`, with `1` in the
coordinates beyond the two lists (the page's tuples fill all `ℓ` coordinates); entries beyond the
first `ℓ` are ignored. Coordinate `j : Fin ℓ` is the page's variable `x_{j+1}`.

Source: derived here. -/
def tuplePoint (ℓ : ℕ) (c x : List ℕ+) : Fin ℓ → ℕ :=
  fun j ↦ (((c ++ x)[j.val]?).getD 1 : ℕ)

/-- **The point `(c̄, x̄)`, unfolded.** Its coordinate `j` is entry `j` of `c̄ ++ x̄`, or `1` when
there is none.

Source: derived here, from the definition. -/
theorem tuplePoint_apply (ℓ : ℕ) (c x : List ℕ+) (j : Fin ℓ) :
    tuplePoint ℓ c x j = (((c ++ x)[j.val]?).getD 1 : ℕ) := by
  rfl

/-- **The forest `H²`.** `H² = ⊎ {T[y, z] : y, z ∈ ℕ_+, y ≠ z}`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.1 (p. 8). -/
abbrev forestTwo : PartOrd.{0} :=
  biguplus fun yz : {yz : ℕ+ × ℕ+ // yz.1 ≠ yz.2} ↦ leafTree yz.1.1 yz.1.2

/-- **The forests `H²_c̄`.** For `n` and `ℓ`, polynomials `p₁, p₂ ∈ ℕ[x_1, …, x_ℓ]` and a tuple
`c̄`, `H²_c̄` is `H²` together with the trees
`T[p₁(c̄, x̄) + x_{ℓ+1}, p₂(c̄, x̄) + x_{ℓ+1}]`, one for each `x̄ ∈ ℕ_+^{ℓ - d₂}` and
`x_{ℓ+1} ∈ ℕ_+`, where `d₂ = 2n - 3`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.1 (p. 8). -/
noncomputable abbrev testForestTwo (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) (c : List ℕ+) :
    PartOrd.{0} :=
  uplus forestTwo (biguplus fun xw : {x : List ℕ+ // x.length = ℓ - (2 * n - 3)} × ℕ+ ↦
    leafTree (MvPolynomial.eval (tuplePoint ℓ c xw.1) p₁ + xw.2)
      (MvPolynomial.eval (tuplePoint ℓ c xw.1) p₂ + xw.2))

/-- **The forests `J²_κ`.** For `κ ∈ ℕ_+ ∪ {ω}`, ordered by `1 < 2 < ⋯ < ω`,
`J²_κ = H² ⊎ ⊎ {T[x, x] : x ∈ ℕ_+, x > κ}`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.1 (p. 8). -/
abbrev compForestTwo (κ : WithTop ℕ+) : PartOrd.{0} :=
  uplus forestTwo (biguplus fun x : {x : ℕ+ // κ < (x : WithTop ℕ+)} ↦ leafTree x x)

/-! ### The forests of level `i + 1` -/

/-- **The forest `H^{i+1}`.** For the forests `J^i_κ` of level `i`, so that `U^i_κ = r ∘ (J^i_κ)^ω`,
`H^{i+1} = ⊎ {U'_{m,x} : m, x ∈ ℕ_+}`, where `U'_{m,x} = (U^i_m)^{+x}`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.2 (p. 10). -/
abbrev forestSucc (J : WithTop ℕ+ → PartOrd.{0}) : PartOrd.{0} :=
  biguplus fun mx : ℕ+ × ℕ+ ↦ addLeaves (omegaCopies (J mx.1)) mx.2

/-- **The forests `H^{i+1}_c̄`.** For the forests `H^i_c̄` and `J^i_κ` of level `i`, so that
`T^i_c̄ = r ∘ (H^i_c̄)^ω`, and a tuple `c̄`,
`H^{i+1}_c̄ = H^{i+1} ⊎ ⊎ {T'_{c̄xy} : x, y ∈ ℕ_+}`, where `T'_{c̄xy} = (T^i_{c̄xy})^{+x}` and
`c̄xy` is `c̄` followed by `x` and `y`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.2 (p. 10). -/
abbrev testForestSucc (H : List ℕ+ → PartOrd.{0}) (J : WithTop ℕ+ → PartOrd.{0})
    (c : List ℕ+) : PartOrd.{0} :=
  uplus (forestSucc J)
    (biguplus fun xy : ℕ+ × ℕ+ ↦ addLeaves (omegaCopies (H (c ++ [xy.1, xy.2]))) xy.1)

/-- **The forests `J^{i+1}_κ`.** For the forests `J^i_κ` of level `i` and `κ ∈ ℕ_+ ∪ {ω}`,
`J^{i+1}_κ = H^{i+1} ⊎ ⊎ {U'_{ω,x} : x ∈ ℕ_+, x < κ}`, where `U'_{ω,x} = (U^i_ω)^{+x}`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1.2 (p. 10). -/
abbrev compForestSucc (J : WithTop ℕ+ → PartOrd.{0}) (κ : WithTop ℕ+) : PartOrd.{0} :=
  uplus (forestSucc J)
    (biguplus fun x : {x : ℕ+ // (x : WithTop ℕ+) < κ} ↦ addLeaves (omegaCopies (J ⊤)) x)

/-! ### The test trees -/

/-- The forests `J^{j+2}_κ`, by induction on `j`. -/
private def compForestAux : ℕ → WithTop ℕ+ → PartOrd.{0}
  | 0 => compForestTwo
  | j + 1 => compForestSucc (compForestAux j)

/-- The forests `H^{j+2}_c̄`, by induction on `j`. -/
private noncomputable def testForestAux (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) :
    ℕ → List ℕ+ → PartOrd.{0}
  | 0 => testForestTwo n ℓ p₁ p₂
  | j + 1 => testForestSucc (testForestAux n ℓ p₁ p₂ j) (compForestAux j)

/-- **The forests `J^i_κ`.** For a level `i ≥ 2` and `κ ∈ ℕ_+ ∪ {ω}`, the forest `J^i_κ`: `J²_κ` at
level `2` (`compForest_two`), and `J^{i+1}_κ` built from the forests `J^i` (`compForest_succ`).
Below level `2` it is `J²_κ`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (pp. 8–10). -/
def compForest (i : ℕ) (κ : WithTop ℕ+) : PartOrd.{0} :=
  compForestAux (i - 2) κ

/-- **The forests `H^i_c̄`.** For `n` and `ℓ`, polynomials `p₁, p₂ ∈ ℕ[x_1, …, x_ℓ]`, a level
`i ≥ 2` and a tuple `c̄`, the forest `H^i_c̄`: `H²_c̄` at level `2` (`testForest_two`), and
`H^{i+1}_c̄` built from the forests `H^i` and `J^i` (`testForest_succ`). Below level `2` it is
`H²_c̄`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1 (pp. 8–10). -/
noncomputable def testForest (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) (i : ℕ) (c : List ℕ+) :
    PartOrd.{0} :=
  testForestAux n ℓ p₁ p₂ (i - 2) c

/-- **The forests `J^i_κ` at level `2`.** `J²_κ` is `compForestTwo κ`.

Source: derived here, from the definition. -/
theorem compForest_two (κ : WithTop ℕ+) : compForest 2 κ = compForestTwo κ := by
  rfl

/-- **The forests `J^{i+1}_κ`.** For a level `i ≥ 2`, `J^{i+1}_κ` is `compForestSucc` of the forests
`J^i`.

Source: derived here, from the definition. -/
theorem compForest_succ {i : ℕ} (hi : 2 ≤ i) (κ : WithTop ℕ+) :
    compForest (i + 1) κ = compForestSucc (compForest i) κ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [compForest, show j + 2 + 1 - 2 = j + 1 by omega]
  rfl

/-- **The forests `H^i_c̄` at level `2`.** `H²_c̄` is `testForestTwo n ℓ p₁ p₂ c̄`.

Source: derived here, from the definition. -/
theorem testForest_two (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) (c : List ℕ+) :
    testForest n ℓ p₁ p₂ 2 c = testForestTwo n ℓ p₁ p₂ c := by
  rfl

/-- **The forests `H^{i+1}_c̄`.** For a level `i ≥ 2`, `H^{i+1}_c̄` is `testForestSucc` of the
forests `H^i` and `J^i`.

Source: derived here, from the definition. -/
theorem testForest_succ (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) {i : ℕ} (hi : 2 ≤ i)
    (c : List ℕ+) :
    testForest n ℓ p₁ p₂ (i + 1) c =
      testForestSucc (testForest n ℓ p₁ p₂ i) (compForest i) c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [testForest, show j + 2 + 1 - 2 = j + 1 by omega]
  rfl

/-- **The test trees `T^i_c̄`.** For `n ≥ 2`, `ℓ > 2n - 3`, nonzero polynomials
`p₁, p₂ ∈ ℕ[x_1, …, x_ℓ]`, a level `2 ≤ i ≤ n` and `c̄ ∈ ℕ_+^{d_i}`, where `d_i = 2n - 2i + 1`,
the test tree `T^i_c̄ = r ∘ (H^i_c̄)^ω`. The definition does not use the conditions on `n`, `ℓ`,
`p₁` and `p₂`, and takes every level and every list `c̄`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1, equations (5) (p. 9) and (8) (p.
10). -/
noncomputable def testTree (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) (i : ℕ) (c : List ℕ+) :
    PartOrd.{0} :=
  addRoot (omegaCopies (testForest n ℓ p₁ p₂ i c))

/-- **The trees `U^i_κ`.** For a level `i ≥ 2` and `κ ∈ ℕ_+ ∪ {ω}`, the tree
`U^i_κ = r ∘ (J^i_κ)^ω`.

Source: the ATLAS roadmap page *Test trees for the isomorphism of automatic trees*; D. Kuske, J. Liu
and M. Lohrey, *The Isomorphism Problem on Classes of Automatic Structures*, LICS 2010
(not read; unverified); read as arXiv:1001.2086v1: Section 4.1, equations (5) (p. 9) and (8) (p.
10). -/
def compTree (i : ℕ) (κ : WithTop ℕ+) : PartOrd.{0} :=
  addRoot (omegaCopies (compForest i κ))

/-- **The test trees, unfolded.** `T^i_c̄ = r ∘ (H^i_c̄)^ω`.

Source: derived here, from the definition. -/
theorem testTree_eq (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) (i : ℕ) (c : List ℕ+) :
    testTree n ℓ p₁ p₂ i c = addRoot (omegaCopies (testForest n ℓ p₁ p₂ i c)) := by
  rfl

/-- **The trees `U^i_κ`, unfolded.** `U^i_κ = r ∘ (J^i_κ)^ω`.

Source: derived here, from the definition. -/
theorem compTree_eq (i : ℕ) (κ : WithTop ℕ+) :
    compTree i κ = addRoot (omegaCopies (compForest i κ)) := by
  rfl

end Cslib.Automata.AutomaticTreeIsomorphism
