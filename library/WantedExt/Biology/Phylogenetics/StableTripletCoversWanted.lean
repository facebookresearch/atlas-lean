/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Basic.Real.Basic
public import WantedExt.Biology.RFOptimalRefinementWanted

/-!
# Triplet covers and four-point completion

The targets concern edge-weight determination by triplet covers and four-point
completion of cord sets containing a shellable lasso.
A cord set on $X$ is a simple graph on $X$: an edge is an unordered pair of distinct
labels. The reference tree is binary; competing trees may have higher degrees.

## References

* [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet cover
  distances* (§§2–5) (not read; unverified)][hubersteel2012triplet].
-/

public section

namespace WantedExt.Biology.Phylogenetics.Lassos

open Cslib.Bioinformatics.Phylogenetics.Splits (DisplaysQuartet edgeSide edgeSplits)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)
open WantedExt.Biology.RFOptimalRefinementWanted (PhyloTree)

variable {X : Type}

/-- The weighting $w$ is positive on every edge of $G$, including pendant edges,
and $d$ gives the sum of the weights along every simple path between the
corresponding labelled vertices. Only values of $w$ on edges matter. -/
def IsProperPathMetric {V : Type} (G : SimpleGraph V) (label : X → V)
    (w : Sym2 V → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ e ∈ G.edgeSet, 0 < w e) ∧
    ∀ x y (p : G.Walk (label x) (label y)), p.IsPath → d x y = (p.edges.map w).sum

/-- Two leaf distance functions are $L$-isometric if they agree on the cords in $L$. -/
def IsLIsometric (L : SimpleGraph X) (d d' : X → X → ℝ) : Prop :=
  ∀ x y, L.Adj x y → d x y = d' x y

/-- An edge-weight lasso distinguishes all positive edge weightings on the fixed tree. -/
def IsEdgeWeightLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X) : Prop :=
  ∀ w w' d d', IsProperPathMetric T.G (fun x => T.label x) w d →
    IsProperPathMetric T.G (fun x => T.label x) w' d' →
    IsLIsometric L d d' → Set.EqOn w w' T.G.edgeSet

/-- A topological lasso forces every competing positively weighted $X$-tree with
matching cord distances to be isomorphic to $T$ by a label-preserving isomorphism.
The competitor has no degree-two vertex but need not be binary. -/
def IsTopologicalLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X) : Prop :=
  ∀ (U : PhyloTree X) w w' d d', IsProperPathMetric T.G (fun x => T.label x) w d →
    IsProperPathMetric U.G (fun x => U.label x) w' d' → IsLIsometric L d d' →
    ∃ e : T.G ≃g U.G, ∀ x, e (T.label x) = U.label x

/-- A strong lasso is both an edge-weight lasso and a topological lasso. -/
def IsStrongLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X) : Prop :=
  IsEdgeWeightLasso T L ∧ IsTopologicalLasso T L

variable [Fintype X] [DecidableEq X]

/-- A transversal selects a member of each cluster, including both sides of every
pendant or internal edge. Its values outside the cluster family are ignored. -/
def IsClusterTransversal (T : UnrootedBinaryTree X) (f : Finset X → X) : Prop :=
  ∀ A ∈ edgeSplits T, f A ∈ A

/-- A stable transversal makes the same choice on every subcluster containing
the selected label.

Source: [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet
cover distances* (§3) (not read; unverified)][hubersteel2012triplet]. -/
def IsStableTransversal (T : UnrootedBinaryTree X) (f : Finset X → X) : Prop :=
  IsClusterTransversal T f ∧
    ∀ A ∈ edgeSplits T, ∀ B ∈ edgeSplits T, B ⊆ A → f A ∈ B → f B = f A

/-- The cords in $L$ are exactly the pairs selected by $f$ from different branches
at some interior vertex. For a neighbour $a$ of $v$, the cluster on the $a$ side
of the edge $va$ is the leaf set of that branch of $T-v$. -/
def InducesTripletCover (T : UnrootedBinaryTree X) (f : Finset X → X)
    (L : SimpleGraph X) : Prop :=
  ∀ x y, L.Adj x y ↔ ∃ v a b : T.V, T.G.degree v = 3 ∧ T.G.Adj v a ∧ T.G.Adj v b ∧
    a ≠ b ∧ f (edgeSide T v a) = x ∧ f (edgeSide T v b) = y

/-- A stable triplet cover is the union, over interior vertices, of the triangles
on their three branch representatives for a single stable transversal. -/
def IsStableTripletCover (T : UnrootedBinaryTree X) (L : SimpleGraph X) : Prop :=
  ∃ f, IsStableTransversal T f ∧ InducesTripletCover T f L

/-- **Shellable lassos.** On a binary tree $T$, a set $L$ of cords is shellable
if its missing cords admit the following order. For each missing $xz$ there must
be two more leaves $y,u$ such that an edge of $T$ separates $x,y$ from $u,z$,
and the other five pairs among these four distinct leaves all lie in $L$ or
precede $xz$ in the order. The ranks of present cords are ignored. -/
def IsShellableLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X) : Prop :=
  ∃ rank : Sym2 X ↪ ℕ, ∀ x z, x ≠ z → ¬L.Adj x z →
    let prior := fun a b => a ≠ b ∧ (L.Adj a b ∨ rank s(a, b) < rank s(x, z))
    ∃ y u, DisplaysQuartet T x y u z ∧ prior x y ∧ prior u z ∧ prior x u ∧
      prior y z ∧ prior y u

/-- For a binary tree on at least three leaves, a triplet cover induced by any
cluster transversal determines the positive edge weights on the given topology.

Source: [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet
cover distances* (§2) (not read; unverified)][hubersteel2012triplet]. -/
theorem_wanted tripletCover_isEdgeWeightLasso (T : UnrootedBinaryTree X) (L : SimpleGraph X)
    (f : Finset X → X) :
    3 ≤ Nat.card X → IsClusterTransversal T f → InducesTripletCover T f L →
      IsEdgeWeightLasso T L

/-- **Four-point extension rule.** Start with each input cord and its observed
value. For four distinct leaves $x,y,u,z$, use the obtained values on the other
five cords to infer the value on $xz$ whenever

$$d(x,y)+d(u,z)<d(x,u)+d(y,z).$$

The inferred value is $d(x,u)+d(y,z)-d(y,u)$. The closure consists of all
unordered pairs with values obtainable in finitely many such steps; the rule
does not query the input distance function at the missing pair.

Source: [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet
cover distances* (§5) (not read; unverified)][hubersteel2012triplet]. -/
inductive FourPointDerivable (L : SimpleGraph X) (d : X → X → ℝ) : Sym2 X → ℝ → Prop where
  /-- The given distance on a cord of the input graph. -/
  | observed (x y : X) (h : L.Adj x y) : FourPointDerivable L d s(x, y) (d x y)
  /-- Given five distances, a strict comparison of two pair sums fixes the sixth. -/
  | extend {x y u z : X} {xy uz xu yz yu : ℝ} (hne : x ≠ z)
      (hxy : FourPointDerivable L d s(x, y) xy) (huz : FourPointDerivable L d s(u, z) uz)
      (hxu : FourPointDerivable L d s(x, u) xu) (hyz : FourPointDerivable L d s(y, z) yz)
      (hyu : FourPointDerivable L d s(y, u) yu) (hlt : xy + uz < xu + yz) :
      FourPointDerivable L d s(x, z) (xu + yz - yu)

/-- **Four-point completion.** For a positively weighted binary tree on at least
three leaves, if $L$ contains a shellable lasso, its four-point closure consists
of every pair of distinct leaves with precisely its true distance.

Source: [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet
cover distances* (§5, Theorem 5.1) (not read; unverified)][hubersteel2012triplet]. -/
theorem_wanted shellableLasso_fourPointClosure (T : UnrootedBinaryTree X) (L : SimpleGraph X)
    (w : Sym2 T.V → ℝ) (d : X → X → ℝ) :
    3 ≤ Nat.card X → (∃ S ≤ L, IsShellableLasso T S) →
      IsProperPathMetric T.G (fun x => T.label x) w d →
      ∀ x z r, FourPointDerivable L d s(x, z) r ↔ x ≠ z ∧ r = d x z

end WantedExt.Biology.Phylogenetics.Lassos
