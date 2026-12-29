/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ValidPlaneTrees
public import MathlibExt.Combinatorics.NoncrossingPartition.Basic

/-!
# Forward paths between plane trees

Use `ValidPlaneTrees.IsPlaneTree` for noncrossing perfect matchings of the one-based contour
labels. A pairing exchange is one of the existing unlabelled type 1 or type 2 moves. Only the
edge sets and moves are used; there is no extra validity condition on the labels.

A tree partition is represented by its blocks of full endpoint sets. Taking the odd labels
in a block recovers the index set used by Heitsch, Huynh and Johnston: every matching pair
has one odd endpoint, and the full block records the alignment of even endpoints as well.

## Reference

C. Heitsch, C. N. Y. Huynh and G. Johnston, *On a barrier height problem for RNA branching*,
arXiv:2303.12227, Sections 2–6, <https://arxiv.org/abs/2303.12227>.
-/

@[expose] public section

namespace PlaneTreeForwardPaths

open Domains.Biology.ComputationalBiology.ValidPlaneTrees

local notation "EdgeSet" => Finset (ℕ × ℕ)
local notation "Tree" n:max => {T : EdgeSet // IsPlaneTree n T}
local notation "EndpointPartition" n:max => Finpartition (Finset.Icc 1 (2 * n))

/-- `Encloses a b` means that the left endpoint of `a` is strictly before that of `b` and
that the right endpoint of `a` is strictly after that of `b`. -/
def Encloses (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∧ b.2 < a.2

/-- Arc `a` is the immediate parent of `b` if both belong to `T` and `a` strictly encloses `b`
with no intervening arc of `T`. -/
def IsParent (T : EdgeSet) (a b : ℕ × ℕ) : Prop :=
  a ∈ T ∧ b ∈ T ∧ Encloses a b ∧ ¬ ∃ c ∈ T, Encloses a c ∧ Encloses c b

/-- Incidence of two distinct arcs of a plane tree: one is the immediate parent of the
other, or they have the same set of parents, including two parentless arcs at the root. -/
def AreIncident (T : EdgeSet) (a b : ℕ × ℕ) : Prop :=
  IsParent T a b ∨ IsParent T b a ∨
    (a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ ∀ c, IsParent T c a ↔ IsParent T c b)

/-- The number `c(T)` of arcs with odd left endpoint in the one-based contour encoding. -/
def oddEdgeCount (T : EdgeSet) : ℕ := (T.filter fun e ↦ e.1 % 2 = 1).card

/-- A forward step is a type 1 or type 2 exchange that increases `c(T)` by one.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Section 2. -/
def ForwardStep (T U : EdgeSet) : Prop :=
  (IsType1Move T U ∨ IsType2Move T U) ∧ oddEdgeCount U = oddEdgeCount T + 1

/-- A forward path between plane trees with `n` edges consists of zero or more forward steps
on that type of trees. -/
def HasForwardPath {n : ℕ} (T U : Tree n) : Prop :=
  Relation.ReflTransGen (fun S V : Tree n ↦ ForwardStep S.val V.val) T U

/-- The arcs of `T` whose two endpoints belong to `B`. -/
def blockEdges (T : EdgeSet) (B : Finset ℕ) : EdgeSet :=
  T.filter fun e ↦ e.1 ∈ B ∧ e.2 ∈ B

/-- Each label in `B` is an endpoint of an arc of `T` with both endpoints in `B`, and any
two such arcs can be joined by a chain of incident arcs within that restriction of `T`. -/
def IsSubtreeBlock (T : EdgeSet) (B : Finset ℕ) : Prop :=
  (∀ i ∈ B, ∃ e ∈ blockEdges T B, e.1 = i ∨ e.2 = i) ∧
    ∀ a ∈ blockEdges T B, ∀ b ∈ blockEdges T B,
      Relation.ReflTransGen
        (fun c d ↦ c ∈ blockEdges T B ∧ d ∈ blockEdges T B ∧ AreIncident T c d) a b

/-- A partition `P` of the `2 * n` contour labels is a common tree partition when every
block is the exact endpoint set of a connected subtree of `T` and of `U`.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Definitions 1–3. -/
def IsTreePartition {n : ℕ} (T U : EdgeSet) (P : EndpointPartition n) : Prop :=
  ∀ B ∈ P.parts, IsSubtreeBlock T B ∧ IsSubtreeBlock U B

/-- A common tree partition that refines every common tree partition of the two trees. -/
def IsLeastTreePartition {n : ℕ} (T U : EdgeSet) (P : EndpointPartition n) : Prop :=
  IsTreePartition T U P ∧ ∀ Q, IsTreePartition T U Q → P ≤ Q

/-- On the one-based labels of `U_p`, each odd label is paired with its successor and each
even label with its predecessor. The formula is only used on `1, …, 2 * p`. -/
def upperStarPartner (i : ℕ) : ℕ := if i % 2 = 1 then i + 1 else i - 1

/-- On the one-based labels of `L_p`, the first and last labels are paired; each interior even
label is paired with its successor and each interior odd label with its predecessor. The
formula is only used on `1, …, 2 * p`. -/
def lowerStarPartner (p i : ℕ) : ℕ :=
  if i = 1 then 2 * p else if i = 2 * p then 1 else
    if i % 2 = 0 then i + 1 else i - 1

/-- In the increasing enumeration of `B`, the induced arcs have the pattern `U_p` when
`upper` is true and `L_p` otherwise. Each label has the same parity as its one-based rank
when `reversed` is false, and opposite parity when it is true. -/
def HasStarPattern (T : EdgeSet) (B : Finset ℕ) (upper reversed : Bool) : Prop :=
  ∃ (p : ℕ) (e : Fin (2 * p) ↪o ℕ),
    Finset.univ.map e.toEmbedding = B ∧
    (∀ i, (e i % 2 = (i.val + 1) % 2) ↔ reversed = false) ∧
    ∀ i j, i < j → ((e i, e j) ∈ T ↔ j.val + 1 =
      (if upper then upperStarPartner (i.val + 1) else lowerStarPartner p (i.val + 1)))

/-- A minmax decomposition is a common tree partition. On each block the pair of induced
subtrees is `L_p, U_p` with parity preserved, or `U_p, L_p` with parity reversed.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Definition 4. -/
def HasMinmaxDecomposition (n : ℕ) (T U : EdgeSet) : Prop :=
  ∃ P : EndpointPartition n, IsTreePartition T U P ∧ ∀ B ∈ P.parts,
    (HasStarPattern T B false false ∧ HasStarPattern U B true false) ∨
      (HasStarPattern T B true true ∧ HasStarPattern U B false true)

variable {n : ℕ}

/-- **Forward-path criterion.** For two plane trees with `n` edges, there is a forward path
from the first to the second if and only if the first has a minmax decomposition with the
second.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Theorem 1. -/
theorem_wanted hasForwardPath_iff_hasMinmaxDecomposition (T U : Tree n) :
    HasForwardPath T U ↔ HasMinmaxDecomposition n T.val U.val

/-- **Minmax order and noncrossing partitions.** There is a bijection from plane trees with
`n` edges to noncrossing partitions of `n` points identifying minmax decomposition with
refinement. In particular, minmax decomposition is a partial order.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Section 6 and Theorem 8. -/
theorem_wanted exists_minmaxOrderEquiv (n : ℕ) :
    ∃ f : Tree n ≃ NoncrossingPartition n,
      ∀ T U, HasMinmaxDecomposition n T.val U.val ↔ f T ≤ f U

/-- **Lower star and common partition along a forward path.** If `T` has a minmax
decomposition with `U`, the least tree partition of the lower star `L_n` and `U` is also a
common tree partition of `T` and `U`.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Theorem 2. -/
theorem_wanted exists_leastTreePartition_lowerStar (T U : Tree n) :
    HasMinmaxDecomposition n T.val U.val →
      ∃ L : Tree n, (∀ i j, 1 ≤ i → i < j → j ≤ 2 * n →
        ((i, j) ∈ L.val ↔ j = lowerStarPartner n i)) ∧
        ∃ P : EndpointPartition n,
          IsLeastTreePartition L.val U.val P ∧ IsTreePartition T.val U.val P

/-- There is a least common tree partition of `T` and `U` that is also a common tree
partition of `T,V` and of `U,V`. On a parity-preserving block the restriction of `V` has
pattern `U_p` if `upper` is true and `L_p` otherwise; on a parity-reversing block the
patterns are swapped. -/
def IsExtremalStarAssembly (n : ℕ) (T U V : EdgeSet) (upper : Bool) : Prop :=
  ∃ P : EndpointPartition n,
    IsLeastTreePartition T U P ∧ IsTreePartition T V P ∧ IsTreePartition U V P ∧
      ∀ B ∈ P.parts, HasStarPattern V B upper false ∨ HasStarPattern V B (!upper) true

/-- **Unique common extremal bounds.** The common upper bound (in the minmax relation) with
fewest odd-left-endpoint arcs and the common lower bound with most such arcs each exist
uniquely. They satisfy the least-partition assembly criterion: the upper bound uses `U_p`
on parity-preserving blocks and `L_p` on parity-reversing blocks, and the lower bound
swaps the patterns.

Source: Heitsch–Huynh–Johnston, arXiv:2303.12227, Theorem 4 and Corollary 7. -/
theorem_wanted existsUnique_extremalBounds (T U : Tree n) :
    let IsMinUpper := fun V : Tree n ↦
      HasMinmaxDecomposition n T.val V.val ∧ HasMinmaxDecomposition n U.val V.val ∧
        ∀ W : Tree n, HasMinmaxDecomposition n T.val W.val →
          HasMinmaxDecomposition n U.val W.val → oddEdgeCount V.val ≤ oddEdgeCount W.val
    let IsMaxLower := fun V : Tree n ↦
      HasMinmaxDecomposition n V.val T.val ∧ HasMinmaxDecomposition n V.val U.val ∧
        ∀ W : Tree n, HasMinmaxDecomposition n W.val T.val →
          HasMinmaxDecomposition n W.val U.val → oddEdgeCount W.val ≤ oddEdgeCount V.val
    (∃! V, IsMinUpper V) ∧ (∃! V, IsMaxLower V) ∧
      (∀ V, IsMinUpper V ↔ IsExtremalStarAssembly n T.val U.val V.val true) ∧
      (∀ V, IsMaxLower V ↔ IsExtremalStarAssembly n T.val U.val V.val false)

end PlaneTreeForwardPaths
