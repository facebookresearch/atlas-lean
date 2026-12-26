/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Combinatorics.Enumerative.HortonPruning
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Set.Card

/-!
# Counting rooted binary perfect phylogenies

A rooted binary perfect phylogeny is a rooted binary tree whose internal vertices have unordered
pairs of subtrees and whose leaves carry positive integers, their multiplicities; its sample size is
the sum of the multiplicities. Shiff and Rosenberg count perfect phylogenies with a given sample
size and a given number of leaves, or a given sample size and a given unlabeled tree shape, by
decomposing them at the root.

Unordered trees are the planar trees `PlaneTree α` of
`MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount` up to the swaps `PlaneTree.Swap` of
the two subtrees of a vertex. Unlabeled shapes are the shapes
`MathlibExt.Combinatorics.Horton.Shape` of `MathlibExt.Combinatorics.Enumerative.HortonPruning`,
which are these trees for labels in `Unit`.

## Main definitions

* `NonPlaneTree α`: rooted binary trees with leaves labeled in `α` and unordered subtrees, with
  `NonPlaneTree.leaf`, `NonPlaneTree.node`, `NonPlaneTree.leaves`, `NonPlaneTree.relabel` and
  `NonPlaneTree.shape`; `NonPlaneTree.equivSum` says that a tree is a leaf or an unordered pair of
  trees.
* `MathlibExt.Combinatorics.Horton.caterpillar n`: for $n \ge 1$, the caterpillar shape with $n$
  leaves; `caterpillar 0` is the one-leaf shape, by convention.
* `PerfectPhylogeny`, with `PerfectPhylogeny.sampleSize`, `PerfectPhylogeny.leafCount` and
  `PerfectPhylogeny.shape`.
* `PerfectPhylogeny.count s n`, `PerfectPhylogeny.shapeCount s T` and
  `PerfectPhylogeny.caterpillarCount s n`: the numbers $b_{s,n}$, $N_{s,T}$ and $g_{s,n}$, with the
  generating functions `PerfectPhylogeny.countSeries n` and `PerfectPhylogeny.caterpillarSeries n`.

## Main results

* `PerfectPhylogeny.counts_with_fixed_leafCount_or_shape`: the recurrences for $b_{s,n}$, $N_{s,T}$
  and $g_{s,n}$, the generating functions $B_n$ and $G_n$, and the closed forms of $b_{s,n}$ for
  $n = 2, 3, 4$.

## Implementation notes

The statements of `PerfectPhylogeny.counts_with_fixed_leafCount_or_shape` are also public theorems
of their own: `PerfectPhylogeny.count_one`, `PerfectPhylogeny.count_eq_sum`,
`PerfectPhylogeny.countSeries_one`, `PerfectPhylogeny.countSeries_eq`,
`PerfectPhylogeny.count_two`, `PerfectPhylogeny.count_three`,
`PerfectPhylogeny.count_four_of_odd`, `PerfectPhylogeny.count_four_of_even`,
`PerfectPhylogeny.shapeCount_of_leafCount_eq_one`, `PerfectPhylogeny.shapeCount_fork_of_ne`,
`PerfectPhylogeny.shapeCount_fork_self`, `PerfectPhylogeny.caterpillarCount_two`,
`PerfectPhylogeny.caterpillarCount_eq_sum` and `PerfectPhylogeny.caterpillarSeries_eq`.

`NonPlaneTree.node` and `NonPlaneTree.leaves` are the constructions `Horton.fork` and
`Horton.leafCount` of `MathlibExt.Combinatorics.Enumerative.HortonPruning`, adapted from unlabeled
to labeled leaves. The proof of `NonPlaneTree.node_comm` is that of `Horton.fork_comm` there, and
the proofs of `NonPlaneTree.leaves_node`, `NonPlaneTree.equivSum_node` and
`NonPlaneTree.shape_node` follow that of `Horton.leafCount_fork` there.
`Horton.Shape` is `NonPlaneTree Unit` by definition, which gives the facts about shapes used here.
Every perfect phylogeny of a given sample size is one of finitely many trees
(`PerfectPhylogeny.instFiniteSampleSize`), so the counts are cardinalities of finite sets.

## References

* [C. E. Shiff and N. A. Rosenberg,
  *Enumeration of rooted binary perfect phylogenies*][shiff2024enumeration]
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.TreeCount

open MathlibExt.Combinatorics

universe u

/-- A non-plane rooted binary tree with leaves labeled by elements of a type $\alpha$: a planar
rooted binary tree whose leaves carry labels in $\alpha$, considered up to exchanging the left and
right subtrees of internal vertices, any number of times. Each internal vertex thus has an unordered
pair of subtrees.

Source: derived here. -/
def NonPlaneTree (α : Type u) : Type u :=
  Quot (PlaneTree.Swap (α := α))

namespace NonPlaneTree

variable {α : Type u}

/-- The non-plane tree of a planar rooted binary tree with labeled leaves: the planar tree up to
exchanging the two subtrees of internal vertices.

Source: derived here. -/
def mk (t : PlaneTree α) : NonPlaneTree α :=
  Quot.mk _ t

/-- The non-plane tree with a single leaf, labeled $a$.

Source: derived here. -/
def leaf (a : α) : NonPlaneTree α :=
  mk (.leaf a)

/-- The non-plane tree whose root has the two given non-plane trees as its subtrees.

Source: derived here. -/
def node : NonPlaneTree α → NonPlaneTree α → NonPlaneTree α :=
  Quot.map₂ PlaneTree.node (fun l _ _ h => PlaneTree.Swap.right l h)
    (fun _ _ r h => PlaneTree.Swap.left r h)

@[simp] theorem node_mk_mk (l r : PlaneTree α) : node (mk l) (mk r) = mk (.node l r) :=
  rfl

-- The order of the two subtrees does not matter. The proof is that of `Horton.fork_comm` in
-- `MathlibExt.Combinatorics.Enumerative.HortonPruning`, for labeled leaves.
theorem node_comm (s t : NonPlaneTree α) : node s t = node t s := by
  induction s using Quot.ind with | _ l =>
  induction t using Quot.ind with | _ r => exact Quot.sound (.root l r)

/-- The multiset of leaf labels of a non-plane tree: each label counted as many times as it occurs
on a leaf.

Source: derived here. -/
def leaves : NonPlaneTree α → Multiset α :=
  Quot.lift PlaneTree.leaves fun _ _ h => swap_leaves h

@[simp] theorem leaves_mk (t : PlaneTree α) : (mk t).leaves = t.leaves :=
  rfl

@[simp] theorem leaves_leaf (a : α) : (leaf a).leaves = {a} :=
  rfl

-- The proof follows that of `Horton.leafCount_fork` in
-- `MathlibExt.Combinatorics.Enumerative.HortonPruning`.
@[simp] theorem leaves_node (s t : NonPlaneTree α) :
    (node s t).leaves = s.leaves + t.leaves := by
  induction s using Quot.ind with | _ l =>
  induction t using Quot.ind with | _ r => rfl

theorem leaves_ne_zero (t : NonPlaneTree α) : t.leaves ≠ 0 := by
  induction t using Quot.ind with | _ t => exact PlaneTree.leaves_ne_zero t

/-- The equivalence between non-plane rooted binary trees with labels in $\alpha$ and the disjoint
union of $\alpha$ with the set of unordered pairs of such trees that sends a tree with a single leaf
to the label of its leaf and every other tree to the unordered pair of the two subtrees of its
root.

Source: derived here. -/
def equivSum : NonPlaneTree α ≃ α ⊕ Sym2 (NonPlaneTree α) where
  toFun := Quot.lift
    (fun t => match t with
      | .leaf a => .inl a
      | .node l r => .inr s(mk l, mk r))
    (fun _ _ h => by
      cases h with
      | root l r => exact congrArg Sum.inr Sym2.eq_swap
      | left r h => exact congrArg (fun x => Sum.inr s(x, mk r)) (Quot.sound h)
      | right l h => exact congrArg (fun x => Sum.inr s(mk l, x)) (Quot.sound h))
  invFun := Sum.elim leaf (Sym2.lift ⟨node, node_comm⟩)
  left_inv t := by
    induction t using Quot.ind with | _ t => cases t <;> rfl
  right_inv x := by
    rcases x with a | p
    · rfl
    · induction p using Sym2.ind with | _ s t =>
      induction s using Quot.ind with | _ l =>
      induction t using Quot.ind with | _ r => rfl

@[simp] theorem equivSum_leaf (a : α) : equivSum (leaf a) = .inl a :=
  rfl

-- The proof follows that of `Horton.leafCount_fork` in
-- `MathlibExt.Combinatorics.Enumerative.HortonPruning`.
@[simp] theorem equivSum_node (s t : NonPlaneTree α) : equivSum (node s t) = .inr s(s, t) := by
  induction s using Quot.ind with | _ l =>
  induction t using Quot.ind with | _ r => rfl

theorem node_eq_node_iff {s t s' t' : NonPlaneTree α} :
    node s t = node s' t' ↔ (s = s' ∧ t = t') ∨ (s = t' ∧ t = s') := by
  rw [← Sym2.eq_iff, ← equivSum.apply_eq_iff_eq, equivSum_node, equivSum_node, Sum.inr.injEq]

theorem leaf_ne_node (a : α) (s t : NonPlaneTree α) : leaf a ≠ node s t := by
  intro h
  have := congrArg equivSum h
  simp at this

theorem leaf_injective : Function.Injective (leaf : α → NonPlaneTree α) := by
  intro a b h
  simpa using congrArg equivSum h

theorem eq_leaf_or_eq_node (t : NonPlaneTree α) :
    (∃ a, t = leaf a) ∨ ∃ s u, t = node s u := by
  induction t using Quot.ind with | _ t =>
  cases t with
  | leaf a => exact .inl ⟨a, rfl⟩
  | node l r => exact .inr ⟨mk l, mk r, rfl⟩

/-- For a map $f$ from $\alpha$ to another type of labels, the non-plane tree obtained by replacing
each leaf label $a$ with $f(a)$.

Source: derived here. -/
def relabel {β : Type*} (f : α → β) : NonPlaneTree α → NonPlaneTree β :=
  Quot.map (PlaneTree.relabel f) fun _ _ h => h.relabel f

@[simp] theorem relabel_leaf {β : Type*} (f : α → β) (a : α) : (leaf a).relabel f = leaf (f a) :=
  rfl

@[simp] theorem relabel_node {β : Type*} (f : α → β) (s t : NonPlaneTree α) :
    (node s t).relabel f = node (s.relabel f) (t.relabel f) := by
  induction s using Quot.ind with | _ l =>
  induction t using Quot.ind with | _ r => rfl

@[simp] theorem leaves_relabel {β : Type*} (f : α → β) (t : NonPlaneTree α) :
    (t.relabel f).leaves = t.leaves.map f := by
  induction t using Quot.ind with | _ t => exact PlaneTree.leaves_relabel f t

/-- The unlabeled shape of a non-plane tree: the unordered rooted binary tree shape obtained by
forgetting the leaf labels.

Source: derived here. -/
def shape (t : NonPlaneTree α) : Horton.Shape :=
  t.relabel fun _ => ()

@[simp] theorem shape_leaf (a : α) : (leaf a).shape = Horton.leaf :=
  rfl

-- The proof follows that of `Horton.leafCount_fork` in
-- `MathlibExt.Combinatorics.Enumerative.HortonPruning`.
@[simp] theorem shape_node (s t : NonPlaneTree α) :
    (node s t).shape = Horton.fork s.shape t.shape := by
  induction s using Quot.ind with | _ l =>
  induction t using Quot.ind with | _ r => rfl

theorem leafCount_shape (t : NonPlaneTree α) : Horton.leafCount t.shape = t.leaves.card := by
  induction t using Quot.ind with | _ t =>
  change (t.relabel fun _ => ()).leaves.card = t.leaves.card
  simp

end NonPlaneTree

end MathlibExt.Biology.Phylogenetics.TreeCount

namespace MathlibExt.Combinatorics.Horton

open MathlibExt.Biology.Phylogenetics.TreeCount

-- Two forks are equal exactly when their pairs of subtrees agree up to order.
theorem fork_eq_fork_iff {s t s' t' : Shape} :
    fork s t = fork s' t' ↔ (s = s' ∧ t = t') ∨ (s = t' ∧ t = s') :=
  NonPlaneTree.node_eq_node_iff (α := Unit)

-- A one-leaf shape is no fork.
theorem leaf_ne_fork (s t : Shape) : leaf ≠ fork s t :=
  NonPlaneTree.leaf_ne_node (α := Unit) () s t

-- The only shape with one leaf is the one-leaf shape.
theorem eq_leaf_of_leafCount_eq_one {T : Shape} (h : leafCount T = 1) :
    T = leaf := by
  induction T using Quot.ind with | _ t =>
  cases t with
  | leaf a => rfl
  | node l r =>
    change (PlaneTree.node l r).leaves.card = 1 at h
    have hl := Multiset.card_pos.2 (PlaneTree.leaves_ne_zero l)
    have hr := Multiset.card_pos.2 (PlaneTree.leaves_ne_zero r)
    simp only [PlaneTree.leaves, Multiset.card_add] at h
    omega

/-- The caterpillar shape with $n \ge 2$ leaves: for $n = 2$ the shape with two leaves, and for
$n \ge 3$ the shape whose root joins the caterpillar shape with $n - 1$ leaves to a single leaf.
For $n \le 1$ it is the one-leaf shape, a convention of this formalization.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§5.1)][shiff2024enumeration], which defines caterpillar shapes for $n \ge 2$ leaves. -/
def caterpillar : ℕ → Shape
  | 0 => leaf
  | 1 => leaf
  | n + 2 => fork (caterpillar (n + 1)) leaf

-- For `n ≥ 1`, the caterpillar shape `caterpillar n` has `n` leaves.
theorem leafCount_caterpillar (n : ℕ) (hn : 1 ≤ n) : leafCount (caterpillar n) = n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show caterpillar (k + 1 + 1) = fork (caterpillar (k + 1)) leaf from rfl,
      leafCount_fork, ih, leafCount_leaf]

end MathlibExt.Combinatorics.Horton

namespace MathlibExt.Biology.Phylogenetics.TreeCount

open MathlibExt.Combinatorics

/-- A rooted binary perfect phylogeny, in the sense of Shiff and Rosenberg: a non-plane rooted
binary tree whose leaves carry positive integers, their multiplicities. Trees that differ by
exchanging the two subtrees of internal vertices give the same perfect phylogeny, and trees with a
single leaf (one for each sample size) are included.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§2.1)][shiff2024enumeration]. -/
def PerfectPhylogeny : Type :=
  {t : NonPlaneTree ℕ // ∀ a ∈ t.leaves, 0 < a}

namespace PerfectPhylogeny

open NonPlaneTree

/-- The sample size of a perfect phylogeny: the sum of its leaf multiplicities.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§2.1)][shiff2024enumeration]. -/
def sampleSize (P : PerfectPhylogeny) : ℕ :=
  P.1.leaves.sum

/-- The number of leaves of a perfect phylogeny.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§2.1)][shiff2024enumeration]. -/
def leafCount (P : PerfectPhylogeny) : ℕ :=
  P.1.leaves.card

/-- The unlabeled tree shape of a perfect phylogeny: its tree with the multiplicities forgotten.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§5, first paragraph)][shiff2024enumeration]. -/
def shape (P : PerfectPhylogeny) : Horton.Shape :=
  P.1.shape

/-- The number $b_{s,n}$ of rooted binary perfect phylogenies with sample size $s$ and $n$ leaves.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§2.3)][shiff2024enumeration]. -/
noncomputable def count (s n : ℕ) : ℕ :=
  Nat.card {P : PerfectPhylogeny // P.sampleSize = s ∧ P.leafCount = n}

/-- The number $N_{s,T}$ of rooted binary perfect phylogenies with sample size $s$ and unlabeled
tree shape $T$.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§2.3)][shiff2024enumeration]. -/
noncomputable def shapeCount (s : ℕ) (T : Horton.Shape) : ℕ :=
  Nat.card {P : PerfectPhylogeny // P.sampleSize = s ∧ P.shape = T}

/-- The number $g_{s,n}$ of rooted binary perfect phylogenies with sample size $s$ whose shape is
the caterpillar shape with $n$ leaves; for $n \le 1$ the caterpillar shape is the one-leaf shape,
by convention.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§2.3)][shiff2024enumeration], which defines $g_{s,n}$ for $n \ge 2$ leaves. -/
noncomputable def caterpillarCount (s n : ℕ) : ℕ :=
  shapeCount s (Horton.caterpillar n)

/-- The generating function $B_n(z) = \sum_{s \ge 0} b_{s,n} z^s$, a formal power series in $z$
with rational coefficients, where $b_{s,n}$ is the number of rooted binary perfect phylogenies with
sample size $s$ and $n$ leaves.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§4.2)][shiff2024enumeration]. -/
noncomputable def countSeries (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun s => (count s n : ℚ)

/-- The generating function $G_n(z) = \sum_{s \ge 0} g_{s,n} z^s$, a formal power series in $z$
with rational coefficients, where $g_{s,n}$ is the number of rooted binary perfect phylogenies with
sample size $s$ whose shape is the caterpillar shape with $n$ leaves (for $n \le 1$ the one-leaf
shape, by convention).

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(§5.1, Proposition 14)][shiff2024enumeration], which defines $G_n$ for $n \ge 2$ leaves. -/
noncomputable def caterpillarSeries (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun s => (caterpillarCount s n : ℚ)

/-! ### Finiteness and counting by finite sets -/

private def Pos (t : NonPlaneTree ℕ) : Prop :=
  ∀ a ∈ t.leaves, 0 < a

private theorem pos_node {s t : NonPlaneTree ℕ} : Pos (node s t) ↔ Pos s ∧ Pos t := by
  simp only [Pos, leaves_node, Multiset.mem_add, or_imp, forall_and]

private theorem pos_leaf {a : ℕ} : Pos (leaf a) ↔ 0 < a := by
  simp [Pos]

private theorem card_le_sum {t : NonPlaneTree ℕ} (h : Pos t) : t.leaves.card ≤ t.leaves.sum := by
  simpa using Multiset.card_nsmul_le_sum (a := 1) h

private theorem one_le_card (t : NonPlaneTree ℕ) : 1 ≤ t.leaves.card :=
  Multiset.card_pos.2 (leaves_ne_zero t)

private theorem finite_pos_sum (s : ℕ) :
    {t : NonPlaneTree ℕ | Pos t ∧ t.leaves.sum = s}.Finite := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  refine ((Set.finite_singleton (leaf s)).union (Set.Finite.biUnion (Set.finite_lt_nat s)
    fun i hi => Set.Finite.biUnion (Set.finite_lt_nat s) fun j hj =>
      (ih i hi).image2 node (ih j hj))).subset ?_
  rintro t ⟨hpos, hsum⟩
  rcases eq_leaf_or_eq_node t with ⟨a, rfl⟩ | ⟨l, r, rfl⟩
  · left
    simp only [leaves_leaf, Multiset.sum_singleton] at hsum
    simp [hsum]
  · right
    obtain ⟨hl, hr⟩ := pos_node.1 hpos
    simp only [leaves_node, Multiset.sum_add] at hsum
    have h1 := (one_le_card l).trans (card_le_sum hl)
    have h2 := (one_le_card r).trans (card_le_sum hr)
    simp only [Set.mem_iUnion, Set.mem_image2, Set.mem_ofPred_eq]
    exact ⟨l.leaves.sum, by omega, r.leaves.sum, by omega, l, ⟨hl, rfl⟩, r, ⟨hr, rfl⟩, rfl⟩

private theorem finite_sizeSet (s : ℕ) (q : NonPlaneTree ℕ → Prop) :
    {t : NonPlaneTree ℕ | Pos t ∧ t.leaves.sum = s ∧ q t}.Finite :=
  (finite_pos_sum s).subset fun _ ht => ⟨ht.1, ht.2.1⟩

private noncomputable def sizeFin (s : ℕ) (q : NonPlaneTree ℕ → Prop) : Finset (NonPlaneTree ℕ) :=
  (finite_sizeSet s q).toFinset

private theorem mem_sizeFin {s : ℕ} {q : NonPlaneTree ℕ → Prop} {t : NonPlaneTree ℕ} :
    t ∈ sizeFin s q ↔ Pos t ∧ t.leaves.sum = s ∧ q t :=
  Set.Finite.mem_toFinset _

private theorem natCard_eq_card (s : ℕ) (q : NonPlaneTree ℕ → Prop) :
    Nat.card {P : PerfectPhylogeny // P.sampleSize = s ∧ q P.1} = (sizeFin s q).card := by
  have e : {P : PerfectPhylogeny // P.sampleSize = s ∧ q P.1} ≃
      {t : NonPlaneTree ℕ // Pos t ∧ (t.leaves.sum = s ∧ q t)} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun t : NonPlaneTree ℕ => Pos t)
      (fun t => t.leaves.sum = s ∧ q t)
  rw [Nat.card_congr e]
  exact Set.ncard_eq_toFinset_card _ (finite_sizeSet s q)

private theorem count_eq_card (s n : ℕ) :
    count s n = (sizeFin s fun t => t.leaves.card = n).card :=
  natCard_eq_card s fun t => t.leaves.card = n

private theorem shapeCount_eq_card (s : ℕ) (T : Horton.Shape) :
    shapeCount s T = (sizeFin s fun t => t.shape = T).card :=
  natCard_eq_card s fun t => t.shape = T

-- There are finitely many perfect phylogenies with a given sample size.
theorem finite_sampleSize_eq (s : ℕ) : {P : PerfectPhylogeny | P.sampleSize = s}.Finite :=
  ((finite_pos_sum s).preimage (f := fun P : PerfectPhylogeny => P.1)
    fun _ _ _ _ h => Subtype.ext h).subset fun P hP => ⟨P.2, hP⟩

instance instFiniteSampleSize (s : ℕ) (q : PerfectPhylogeny → Prop) :
    Finite {P : PerfectPhylogeny // P.sampleSize = s ∧ q P} :=
  Set.Finite.to_subtype (s := {P : PerfectPhylogeny | P.sampleSize = s ∧ q P})
    ((finite_sampleSize_eq s).subset fun _ hP => hP.1)

/-! ### Unordered pairs -/

private theorem card_add_card_diag {X : Type*} [DecidableEq X] (f : X → X → X)
    (hf : ∀ {x y x' y' : X}, f x y = f x' y' ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x'))
    (D : Finset (X × X)) (hD : ∀ p ∈ D, p.swap ∈ D) :
    D.card + (D.filter fun p => p.1 = p.2).card = 2 * (D.image fun p => f p.1 p.2).card := by
  set g : X × X → X := fun p => f p.1 p.2 with hg
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := D.image g)
      (fun p hp => Finset.mem_image_of_mem g hp),
    Finset.card_eq_sum_card_fiberwise (f := g) (t := D.image g)
      (fun p hp => Finset.mem_image_of_mem g (Finset.mem_filter.1 hp).1),
    ← Finset.sum_add_distrib, Finset.card_eq_sum_ones (D.image g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hc
  have hfib : D.filter (fun p => g p = g (x, y)) = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hg]
    constructor
    · rintro ⟨-, h⟩
      exact hf.1 h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hxy, rfl⟩
      · exact ⟨hD _ hxy, hf.2 (Or.inr ⟨rfl, rfl⟩)⟩
  rw [Finset.filter_comm, hfib]
  by_cases h : x = y
  · subst h
    simp [Finset.filter_singleton]
  · rw [Finset.card_pair (by simp [h])]
    have : ({(x, y), (y, x)} : Finset (X × X)).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Finset.notMem_empty, iff_false, not_and]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> intro h' <;> exact h (by simp_all)
    simp [this]

/-! ### A fixed number of leaves -/

private theorem two_mul_count (s n : ℕ) (hn : 2 ≤ n) :
    2 * count s n = (∑ j ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal s,
      count p.1 (n - j) * count p.2 j) + if Even s ∧ Even n then count (s / 2) (n / 2) else 0 := by
  classical
  let F : ℕ → ℕ → Finset (NonPlaneTree ℕ) := fun a k => sizeFin a fun t => t.leaves.card = k
  have hF : ∀ {a k t}, t ∈ F a k ↔ Pos t ∧ t.leaves.sum = a ∧ t.leaves.card = k :=
    fun {_ _ _} => mem_sizeFin
  let D : Finset (NonPlaneTree ℕ × NonPlaneTree ℕ) :=
    (Finset.range (n + 1)).biUnion fun j =>
      (Finset.antidiagonal s).biUnion fun p => F p.1 (n - j) ×ˢ F p.2 j
  have hD : ∀ {L R : NonPlaneTree ℕ}, (L, R) ∈ D ↔ Pos L ∧ Pos R ∧
      L.leaves.sum + R.leaves.sum = s ∧ L.leaves.card + R.leaves.card = n := by
    intro L R
    simp only [D, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
      Finset.mem_product, hF]
    constructor
    · rintro ⟨j, hj, p, hp, ⟨hL, hLs, hLc⟩, ⟨hR, hRs, hRc⟩⟩
      exact ⟨hL, hR, by omega, by omega⟩
    · rintro ⟨hL, hR, hs, hc⟩
      exact ⟨R.leaves.card, by omega, (L.leaves.sum, R.leaves.sum), hs, ⟨hL, rfl, by omega⟩,
        ⟨hR, rfl, rfl⟩⟩
  have hswap : ∀ p ∈ D, p.swap ∈ D := by
    rintro ⟨L, R⟩ h
    rw [hD] at h
    rw [Prod.swap_prod_mk, hD]
    exact ⟨h.2.1, h.1, by omega, by omega⟩
  have himage : D.image (fun p => node p.1 p.2) = F s n := by
    ext t
    simp only [Finset.mem_image, Prod.exists, hF]
    constructor
    · rintro ⟨L, R, h, rfl⟩
      rw [hD] at h
      simp only [pos_node, leaves_node, Multiset.sum_add, Multiset.card_add]
      exact ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
    · rintro ⟨hpos, hsum, hcard⟩
      rcases eq_leaf_or_eq_node t with ⟨a, rfl⟩ | ⟨L, R, rfl⟩
      · simp only [leaves_leaf, Multiset.card_singleton] at hcard
        omega
      · refine ⟨L, R, ?_, rfl⟩
        rw [hD]
        simp only [pos_node, leaves_node, Multiset.sum_add, Multiset.card_add] at hpos hsum hcard
        exact ⟨hpos.1, hpos.2, hsum, hcard⟩
  have hdiag : (D.filter fun p => p.1 = p.2).card =
      if Even s ∧ Even n then count (s / 2) (n / 2) else 0 := by
    split_ifs with h
    · obtain ⟨⟨a, rfl⟩, ⟨k, rfl⟩⟩ := h
      rw [count_eq_card]
      have : D.filter (fun p => p.1 = p.2) = (F ((a + a) / 2) ((k + k) / 2)).map
          ⟨fun t => (t, t), fun x y h => (Prod.mk.inj h).1⟩ := by
        ext ⟨L, R⟩
        simp only [Finset.mem_filter, hD, Finset.mem_map, hF]
        constructor
        · rintro ⟨⟨hL, -, hs, hc⟩, rfl⟩
          exact ⟨L, ⟨hL, by omega, by omega⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hts, htc⟩, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨⟨ht, ht, by omega, by omega⟩, rfl⟩
      rw [this, Finset.card_map]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨L, R⟩ hLR (rfl : L = R)
      rw [hD] at hLR
      exact h ⟨⟨L.leaves.sum, by omega⟩, ⟨L.leaves.card, by omega⟩⟩
  have hcardD : D.card = ∑ j ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal s,
      count p.1 (n - j) * count p.2 j := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_product, count_eq_card, count_eq_card]
      · intro p hp p' hp' hpp'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨L, R⟩ h1 h2
        simp only [Finset.mem_product, hF] at h1 h2
        simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hp hp'
        exact hpp' (Prod.ext (by omega) (by omega))
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨L, R⟩ h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_product, hF] at h1 h2
      obtain ⟨p, -, -, -, -, hc⟩ := h1
      obtain ⟨p', -, -, -, -, hc'⟩ := h2
      exact hjj' (hc.symm.trans hc')
  rw [count_eq_card]
  change 2 * (F s n).card = _
  rw [← himage, ← hcardD, ← hdiag]
  exact (card_add_card_diag node (fun {_ _ _ _} => node_eq_node_iff) D hswap).symm

private theorem count_eq_zero_of_lt {s n : ℕ} (h : s < n) : count s n = 0 := by
  rw [count_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_sizeFin] at ht
  have := card_le_sum ht.1
  omega

private theorem count_zero_right (s : ℕ) : count s 0 = 0 := by
  rw [count_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_sizeFin] at ht
  have := one_le_card t
  omega

private theorem count_one_eq (s : ℕ) : count s 1 = if 1 ≤ s then 1 else 0 := by
  classical
  rw [count_eq_card]
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨leaf s, ?_⟩
    ext t
    rw [mem_sizeFin, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hs, hc⟩
      rcases eq_leaf_or_eq_node t with ⟨a, rfl⟩ | ⟨L, R, rfl⟩
      · simp only [leaves_leaf, Multiset.sum_singleton] at hs
        rw [hs]
      · simp only [leaves_node, Multiset.card_add] at hc
        have := one_le_card L
        have := one_le_card R
        omega
    · rintro rfl
      exact ⟨pos_leaf.2 h, by simp, by simp⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_sizeFin] at ht
    have := (one_le_card t).trans (card_le_sum ht.1)
    omega

-- The first statement of `counts_with_fixed_leafCount_or_shape`.
theorem count_one (s : ℕ) (hs : 1 ≤ s) : count s 1 = 1 := by
  rw [count_one_eq, ite_eq_left hs]

private theorem two_mul_count_Icc (s n : ℕ) (hn : 2 ≤ n) :
    2 * count s n = (∑ j ∈ Finset.Icc 1 (n - 1), ∑ p ∈ Finset.antidiagonal s,
      count p.1 (n - j) * count p.2 j) + if Even s ∧ Even n then count (s / 2) (n / 2) else 0 := by
  rw [two_mul_count s n hn]
  congr 1
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj'
    apply Finset.sum_eq_zero
    intro p _
    rcases hj' with h | h
    · obtain rfl : j = 0 := by omega
      rw [count_zero_right, mul_zero]
    · obtain rfl : j = n := by omega
      rw [Nat.sub_self, count_zero_right, zero_mul]

private theorem sum_antidiagonal_count_eq (s n j : ℕ) (hj : j < n) (hn : n ≤ s) :
    ∑ p ∈ Finset.antidiagonal s, count p.1 (n - j) * count p.2 j =
      ∑ i ∈ Finset.Icc j (s - n + j), count (s - i) (n - j) * count i j := by
  have h1 : ∑ p ∈ Finset.antidiagonal s, count p.1 (n - j) * count p.2 j =
      ∑ k ∈ Finset.range (s + 1), count (s - k) (n - j) * count k j := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => count c (n - j) * count a j) s
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i hi hi'
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi'
    rcases hi' with h | h
    · rw [count_eq_zero_of_lt h, mul_zero]
    · rw [count_eq_zero_of_lt (by omega : s - i < n - j), zero_mul]

-- The second statement of `counts_with_fixed_leafCount_or_shape`.
theorem count_eq_sum (s n : ℕ) (hn : 2 ≤ n) (hns : n ≤ s) :
    (count s n : ℚ) = (∑ j ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc j (s - n + j),
      (1 / 2 : ℚ) * count (s - i) (n - j) * count i j) +
      if Even s ∧ Even n then (1 / 2 : ℚ) * count (s / 2) (n / 2) else 0 := by
  have h := two_mul_count_Icc s n hn
  rw [Finset.sum_congr rfl fun j hj => sum_antidiagonal_count_eq s n j
    (by simp only [Finset.mem_Icc] at hj; omega) hns] at h
  have hq : (2 * count s n : ℚ) = (∑ j ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc j (s - n + j),
      (count (s - i) (n - j) * count i j : ℚ)) +
      if Even s ∧ Even n then (count (s / 2) (n / 2) : ℚ) else 0 := by
    exact_mod_cast h
  have key : (count s n : ℚ) = (1 / 2) * (2 * count s n) := by ring
  rw [key, hq, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · split_ifs <;> ring

-- The third statement of `counts_with_fixed_leafCount_or_shape`.
theorem countSeries_one : countSeries 1 = PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext s
  rw [mul_sub, mul_one, map_sub]
  rcases s with _ | s
  · simp [countSeries, count_one_eq]
  · rw [PowerSeries.coeff_succ_mul_X]
    simp only [countSeries, PowerSeries.coeff_mk, count_one_eq, PowerSeries.coeff_X]
    rcases s with _ | s <;> simp

-- The fourth statement of `counts_with_fixed_leafCount_or_shape`.
theorem countSeries_eq (n : ℕ) (hn : 2 ≤ n) :
    countSeries n = (∑ j ∈ Finset.Icc 1 (n - 1),
      (1 / 2 : ℚ) • (countSeries (n - j) * countSeries j)) +
      if Even n then (1 / 2 : ℚ) • PowerSeries.expand 2 two_ne_zero (countSeries (n / 2))
      else 0 := by
  ext s
  have h := two_mul_count_Icc s n hn
  have hq : (2 * count s n : ℚ) = (∑ j ∈ Finset.Icc 1 (n - 1), ∑ p ∈ Finset.antidiagonal s,
      (count p.1 (n - j) * count p.2 j : ℚ)) +
      if Even s ∧ Even n then (count (s / 2) (n / 2) : ℚ) else 0 := by
    exact_mod_cast h
  have key : (count s n : ℚ) = (1 / 2) * (2 * count s n) := by ring
  rw [map_add, map_sum]
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mul, countSeries, PowerSeries.coeff_mk,
    smul_eq_mul]
  rw [key, hq, mul_add, Finset.mul_sum]
  congr 1
  by_cases hn' : Even n
  · by_cases hs : Even s
    · rw [ite_eq_left ⟨hs, hn'⟩, ite_eq_left hn', PowerSeries.coeff_smul, PowerSeries.coeff_expand,
        ite_eq_left (even_iff_two_dvd.1 hs)]
      simp [PowerSeries.coeff_mk, smul_eq_mul]
    · rw [ite_eq_right (fun h => hs h.1), ite_eq_left hn', PowerSeries.coeff_smul,
        PowerSeries.coeff_expand,
        ite_eq_right (fun h => hs (even_iff_two_dvd.2 h))]
      simp
  · rw [ite_eq_right (fun h => hn' h.2), ite_eq_right hn']
    simp

/-! ### Closed forms for two, three and four leaves -/

private theorem sum_antidiagonal_mul_count_one (f : ℕ → ℕ) (s : ℕ) :
    ∑ p ∈ Finset.antidiagonal s, f p.1 * count p.2 1 = ∑ a ∈ Finset.range s, f a := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => f a * count c 1),
    Finset.sum_range_succ, Nat.sub_self, count_one_eq, ite_eq_right (by omega), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [count_one_eq, ite_eq_left (by omega), mul_one]

private theorem sum_antidiagonal_count_one_mul (f : ℕ → ℕ) (s : ℕ) :
    ∑ p ∈ Finset.antidiagonal s, count p.1 1 * f p.2 = ∑ a ∈ Finset.range s, f a := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (count _ 1)]
  exact sum_antidiagonal_mul_count_one f s

-- The fifth statement of `counts_with_fixed_leafCount_or_shape`.
theorem count_two (s : ℕ) : count s 2 = s / 2 := by
  have h := two_mul_count_Icc s 2 le_rfl
  have e : ∑ p ∈ Finset.antidiagonal s, count p.1 1 * count p.2 1 =
      ∑ a ∈ Finset.range s, count a 1 :=
    sum_antidiagonal_mul_count_one (fun a => count a 1) s
  simp only [Nat.reduceSub, Nat.reduceDiv, Finset.Icc_self, Finset.sum_singleton, e] at h
  have hsum : ∀ k, ∑ a ∈ Finset.range k, count a 1 = k - 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, count_one_eq]
      split_ifs <;> omega
  rw [hsum, count_one_eq] at h
  simp only [Nat.even_iff] at h
  split_ifs at h <;> omega

private theorem count_three_eq_sum (s : ℕ) : count s 3 = ∑ a ∈ Finset.range s, a / 2 := by
  have h := two_mul_count_Icc s 3 (by norm_num)
  have h3 : ¬ (Even s ∧ Even 3) := fun h => absurd h.2 (by decide)
  rw [ite_eq_right h3, add_zero, show Finset.Icc 1 (3 - 1) = {1, 2} from rfl,
    Finset.sum_pair (by norm_num)] at h
  have e1 : ∑ p ∈ Finset.antidiagonal s, count p.1 (3 - 1) * count p.2 1 =
      ∑ a ∈ Finset.range s, a / 2 := by
    rw [← sum_antidiagonal_mul_count_one (fun a => a / 2) s]
    simp [count_two]
  have e2 : ∑ p ∈ Finset.antidiagonal s, count p.1 (3 - 2) * count p.2 2 =
      ∑ a ∈ Finset.range s, a / 2 := by
    rw [← sum_antidiagonal_count_one_mul (fun a => a / 2) s]
    simp [count_two]
  rw [e1, e2] at h
  omega

private theorem halfSum_aux (m : ℕ) :
    (∑ a ∈ Finset.range (2 * m), a / 2) + m = m * m ∧
      ∑ a ∈ Finset.range (2 * m + 1), a / 2 = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨-, h2⟩ := ih
    have e1 : ∑ a ∈ Finset.range (2 * (m + 1)), a / 2 =
        ∑ a ∈ Finset.range (2 * m + 1), a / 2 + m := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
        show (2 * m + 1) / 2 = m by omega]
    have e2 : ∑ a ∈ Finset.range (2 * (m + 1) + 1), a / 2 =
        ∑ a ∈ Finset.range (2 * (m + 1)), a / 2 + (m + 1) := by
      rw [Finset.sum_range_succ, show 2 * (m + 1) / 2 = m + 1 by omega]
    constructor
    · rw [e1, h2]
      ring
    · rw [e2, e1, h2]
      ring

private theorem halfSum_even (m : ℕ) :
    ((∑ a ∈ Finset.range (2 * m), a / 2 : ℕ) : ℚ) = m * (m - 1) := by
  have h : ((∑ a ∈ Finset.range (2 * m), a / 2 : ℕ) : ℚ) + (m : ℚ) = (m : ℚ) * m := by
    exact_mod_cast (halfSum_aux m).1
  linear_combination h

private theorem halfSum_odd (m : ℕ) :
    ((∑ a ∈ Finset.range (2 * m + 1), a / 2 : ℕ) : ℚ) = m * m := by
  rw [(halfSum_aux m).2]
  push_cast
  ring

-- The sixth statement of `counts_with_fixed_leafCount_or_shape`.
theorem count_three (s : ℕ) :
    (count s 3 : ℤ) = ⌊((s : ℚ) - 1) / 2⌋ * ⌈((s : ℚ) - 1) / 2⌉ := by
  rw [count_three_eq_sum]
  rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · norm_num
    · have hfl : ⌊(((2 * (m + 1) : ℕ) : ℚ) - 1) / 2⌋ = m := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hce : ⌈(((2 * (m + 1) : ℕ) : ℚ) - 1) / 2⌉ = m + 1 := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hfl, hce]
      have hq : ((∑ a ∈ Finset.range (2 * (m + 1)), a / 2 : ℕ) : ℚ) = (m : ℚ) * (m + 1) := by
        rw [halfSum_even]
        push_cast
        ring
      have : ((∑ a ∈ Finset.range (2 * (m + 1)), a / 2 : ℕ) : ℤ) = m * (m + 1) := by
        exact_mod_cast hq
      rw [this]
  · have h := (halfSum_aux m).2
    have : (((2 * m + 1 : ℕ) : ℚ) - 1) / 2 = ((m : ℤ) : ℚ) := by
      push_cast
      ring
    rw [h, this, Int.floor_intCast, Int.ceil_intCast]
    push_cast
    ring

private theorem sum_count_three_aux (m : ℕ) :
    ((∑ a ∈ Finset.range (2 * m), count a 3 : ℕ) : ℚ) = m * (m - 1) * (4 * m - 5) / 6 ∧
      ((∑ a ∈ Finset.range (2 * m + 1), count a 3 : ℕ) : ℚ) = m * (m - 1) * (4 * m + 1) / 6 := by
  have hodd : ∀ k : ℕ, ((∑ a ∈ Finset.range (2 * k + 1), count a 3 : ℕ) : ℚ) =
      ((∑ a ∈ Finset.range (2 * k), count a 3 : ℕ) : ℚ) + k * (k - 1) := by
    intro k
    rw [Finset.sum_range_succ, Nat.cast_add, count_three_eq_sum, halfSum_even]
  induction m with
  | zero => simp [count_eq_zero_of_lt (show 0 < 3 by norm_num)]
  | succ m ih =>
    have heven : ((∑ a ∈ Finset.range (2 * (m + 1)), count a 3 : ℕ) : ℚ) =
        ((∑ a ∈ Finset.range (2 * m + 1), count a 3 : ℕ) : ℚ) + m * m := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Nat.cast_add,
        count_three_eq_sum, halfSum_odd]
    have h1 : ((∑ a ∈ Finset.range (2 * (m + 1)), count a 3 : ℕ) : ℚ) =
        (m + 1 : ℕ) * ((m + 1 : ℕ) - 1) * (4 * (m + 1 : ℕ) - 5) / 6 := by
      rw [heven, ih.2]
      push_cast
      ring
    refine ⟨h1, ?_⟩
    rw [hodd, h1]
    push_cast
    ring

private theorem convolution_step (s : ℕ) :
    ∑ k ∈ Finset.range (s + 2 + 1), k / 2 * ((s + 2 - k) / 2) =
      ∑ k ∈ Finset.range (s + 1), k / 2 * ((s - k) / 2) + ∑ a ∈ Finset.range (s + 1), a / 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, show (s + 2 - (s + 2)) / 2 = 0 by omega,
    show (s + 2 - (s + 1)) / 2 = 0 by omega, mul_zero, mul_zero, add_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show (s + 2 - k) / 2 = (s - k) / 2 + 1 by omega, mul_add, mul_one]

private theorem convolution_aux (m : ℕ) :
    ((∑ k ∈ Finset.range (2 * m + 1), k / 2 * ((2 * m - k) / 2) : ℕ) : ℚ) =
        (m - 1) * m * (2 * m - 1) / 6 ∧
      ((∑ k ∈ Finset.range (2 * m + 1 + 1), k / 2 * ((2 * m + 1 - k) / 2) : ℕ) : ℚ) =
        (m - 1) * m * (m + 1) / 3 := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    constructor
    · rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, show 2 * (m + 1) = 2 * m + 2 by ring,
        convolution_step, Nat.cast_add, ih.1, halfSum_odd]
      push_cast
      ring
    · rw [show 2 * (m + 1) + 1 + 1 = 2 * m + 1 + 2 + 1 by ring,
        show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, convolution_step, Nat.cast_add, ih.2,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, halfSum_even]
      push_cast
      ring

private theorem two_mul_count_four (s : ℕ) :
    2 * count s 4 = 2 * ∑ a ∈ Finset.range s, count a 3 +
      ∑ k ∈ Finset.range (s + 1), k / 2 * ((s - k) / 2) + if Even s then s / 4 else 0 := by
  have h := two_mul_count_Icc s 4 (by norm_num)
  rw [show Finset.Icc 1 (4 - 1) = {1, 2, 3} from rfl, Finset.sum_insert (by norm_num),
    Finset.sum_pair (by norm_num)] at h
  have e1 : ∑ p ∈ Finset.antidiagonal s, count p.1 (4 - 1) * count p.2 1 =
      ∑ a ∈ Finset.range s, count a 3 :=
    sum_antidiagonal_mul_count_one (fun a => count a 3) s
  have e3 : ∑ p ∈ Finset.antidiagonal s, count p.1 (4 - 3) * count p.2 3 =
      ∑ a ∈ Finset.range s, count a 3 :=
    sum_antidiagonal_count_one_mul (fun a => count a 3) s
  have e2 : ∑ p ∈ Finset.antidiagonal s, count p.1 (4 - 2) * count p.2 2 =
      ∑ k ∈ Finset.range (s + 1), k / 2 * ((s - k) / 2) := by
    simp only [Nat.reduceSub, count_two]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => a / 2 * (c / 2)) s
  have e4 : (if Even s ∧ Even 4 then count (s / 2) (4 / 2) else 0) =
      if Even s then s / 4 else 0 := by
    simp only [Nat.reduceDiv, count_two, Nat.div_div_eq_div_mul, show Even 4 by decide, and_true]
  rw [e1, e2, e3, e4] at h
  omega

-- The seventh statement of `counts_with_fixed_leafCount_or_shape`, for every odd `s`.
theorem count_four_of_odd (s : ℕ) (hs : Odd s) :
    (count s 4 : ℚ) = (s - 1) * (s - 3) * (5 * s - 1) / 48 := by
  obtain ⟨m, rfl⟩ := hs
  have h := two_mul_count_four (2 * m + 1)
  rw [ite_eq_right (by simp [parity_simps])] at h
  have hq : (2 * count (2 * m + 1) 4 : ℚ) =
      2 * ((∑ a ∈ Finset.range (2 * m + 1), count a 3 : ℕ) : ℚ) +
        ((∑ k ∈ Finset.range (2 * m + 1 + 1), k / 2 * ((2 * m + 1 - k) / 2) : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [(sum_count_three_aux m).2, (convolution_aux m).2] at hq
  push_cast
  linear_combination hq / 2

-- The eighth statement of `counts_with_fixed_leafCount_or_shape`, for every even `s`.
theorem count_four_of_even (s : ℕ) (hs : Even s) :
    (count s 4 : ℚ) = s * (s - 2) * (5 * s - 11) / 48 + 1 / 2 * ((s / 4 : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ := hs
  have h := two_mul_count_four (m + m)
  rw [ite_eq_left ⟨m, rfl⟩] at h
  rw [show m + m = 2 * m by ring] at h ⊢
  have hq : (2 * count (2 * m) 4 : ℚ) =
      2 * ((∑ a ∈ Finset.range (2 * m), count a 3 : ℕ) : ℚ) +
        ((∑ k ∈ Finset.range (2 * m + 1), k / 2 * ((2 * m - k) / 2) : ℕ) : ℚ) +
          ((2 * m / 4 : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [(sum_count_three_aux m).1, (convolution_aux m).1] at hq
  push_cast
  linear_combination hq / 2

/-! ### A fixed tree shape -/

private theorem shapeCount_eq_zero_of_lt {s : ℕ} {T : Horton.Shape} (h : s < Horton.leafCount T) :
    shapeCount s T = 0 := by
  rw [shapeCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_sizeFin] at ht
  have := card_le_sum ht.1
  rw [← ht.2.2, leafCount_shape] at h
  omega

private theorem shape_eq_leaf_iff (t : NonPlaneTree ℕ) :
    t.shape = Horton.leaf ↔ t.leaves.card = 1 := by
  rcases eq_leaf_or_eq_node t with ⟨a, rfl⟩ | ⟨L, R, rfl⟩
  · simp
  · simp only [shape_node, leaves_node, Multiset.card_add]
    have := one_le_card L
    have := one_le_card R
    exact ⟨fun h => absurd h.symm (Horton.leaf_ne_fork _ _), fun h => by omega⟩

private theorem shapeCount_leaf_eq_count (s : ℕ) : shapeCount s Horton.leaf = count s 1 := by
  rw [shapeCount_eq_card, count_eq_card]
  congr 1
  ext t
  simp only [mem_sizeFin, shape_eq_leaf_iff]

private theorem mem_shape_fork {s : ℕ} {Tl Tr : Horton.Shape} {t : NonPlaneTree ℕ} :
    (Pos t ∧ t.leaves.sum = s ∧ t.shape = Horton.fork Tl Tr) ↔
      ∃ L R, t = node L R ∧ Pos L ∧ Pos R ∧ L.leaves.sum + R.leaves.sum = s ∧
        L.shape = Tl ∧ R.shape = Tr := by
  constructor
  · rintro ⟨hpos, hsum, hshape⟩
    rcases eq_leaf_or_eq_node t with ⟨a, rfl⟩ | ⟨L, R, rfl⟩
    · exact absurd hshape (Horton.leaf_ne_fork _ _)
    · rw [pos_node] at hpos
      simp only [leaves_node, Multiset.sum_add] at hsum
      rw [shape_node, Horton.fork_eq_fork_iff] at hshape
      rcases hshape with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨L, R, rfl, hpos.1, hpos.2, hsum, h1, h2⟩
      · exact ⟨R, L, node_comm _ _, hpos.2, hpos.1, by omega, h2, h1⟩
  · rintro ⟨L, R, rfl, hL, hR, hsum, h1, h2⟩
    simp only [pos_node, leaves_node, Multiset.sum_add, shape_node]
    exact ⟨⟨hL, hR⟩, hsum, by rw [h1, h2]⟩

private theorem shape_pairs (s : ℕ) (Tl Tr : Horton.Shape) :
    ∃ D : Finset (NonPlaneTree ℕ × NonPlaneTree ℕ),
      (∀ L R, (L, R) ∈ D ↔ Pos L ∧ Pos R ∧ L.leaves.sum + R.leaves.sum = s ∧
        L.shape = Tl ∧ R.shape = Tr) ∧
      D.card = ∑ p ∈ Finset.antidiagonal s, shapeCount p.1 Tl * shapeCount p.2 Tr ∧
      ∀ t, (t ∈ sizeFin s fun t => t.shape = Horton.fork Tl Tr) ↔ ∃ p ∈ D, node p.1 p.2 = t := by
  classical
  let G : ℕ → Horton.Shape → Finset (NonPlaneTree ℕ) := fun a T => sizeFin a fun t => t.shape = T
  have hG : ∀ {a T t}, t ∈ G a T ↔ Pos t ∧ t.leaves.sum = a ∧ t.shape = T :=
    fun {_ _ _} => mem_sizeFin
  refine ⟨(Finset.antidiagonal s).biUnion fun p => G p.1 Tl ×ˢ G p.2 Tr, ?_, ?_, ?_⟩
  · intro L R
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, hG]
    constructor
    · rintro ⟨p, hp, ⟨hL, hLs, hLt⟩, ⟨hR, hRs, hRt⟩⟩
      exact ⟨hL, hR, by omega, hLt, hRt⟩
    · rintro ⟨hL, hR, hs, hLt, hRt⟩
      exact ⟨(L.leaves.sum, R.leaves.sum), hs, ⟨hL, rfl, hLt⟩, ⟨hR, rfl, hRt⟩⟩
  · rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_product, shapeCount_eq_card, shapeCount_eq_card]
    · intro p hp p' hp' hpp'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨L, R⟩ h1 h2
      simp only [Finset.mem_product, hG] at h1 h2
      simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hp hp'
      exact hpp' (Prod.ext (by omega) (by omega))
  · intro t
    rw [mem_sizeFin, mem_shape_fork]
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product,
      hG, Prod.exists]
    constructor
    · rintro ⟨L, R, rfl, hL, hR, hs, hLt, hRt⟩
      exact ⟨L, R, ⟨L.leaves.sum, R.leaves.sum, hs, ⟨hL, rfl, hLt⟩, hR, rfl, hRt⟩, rfl⟩
    · rintro ⟨L, R, ⟨a, b, hab, ⟨hL, hLs, hLt⟩, hR, hRs, hRt⟩, rfl⟩
      exact ⟨L, R, rfl, hL, hR, by omega, hLt, hRt⟩

private theorem shapeCount_fork_of_ne_antidiagonal (s : ℕ) {Tl Tr : Horton.Shape} (h : Tl ≠ Tr) :
    shapeCount s (Horton.fork Tl Tr) =
      ∑ p ∈ Finset.antidiagonal s, shapeCount p.1 Tl * shapeCount p.2 Tr := by
  classical
  obtain ⟨D, hD, hcard, hmem⟩ := shape_pairs s Tl Tr
  have himage :
      D.image (fun p => node p.1 p.2) = sizeFin s fun t => t.shape = Horton.fork Tl Tr := by
    ext t
    rw [hmem, Finset.mem_image]
  rw [shapeCount_eq_card, ← himage, ← hcard]
  refine Finset.card_image_of_injOn ?_
  rintro ⟨L, R⟩ h1 ⟨L', R'⟩ h2 heq
  rw [Finset.mem_coe, hD] at h1 h2
  simp only at heq
  rcases node_eq_node_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (h1.2.2.2.1.symm.trans h2.2.2.2.2) h

private theorem two_mul_shapeCount_fork_self (s : ℕ) (T : Horton.Shape) :
    2 * shapeCount s (Horton.fork T T) =
      (∑ p ∈ Finset.antidiagonal s, shapeCount p.1 T * shapeCount p.2 T) +
        if Even s then shapeCount (s / 2) T else 0 := by
  classical
  obtain ⟨D, hD, hcard, hmem⟩ := shape_pairs s T T
  have himage : D.image (fun p => node p.1 p.2) = sizeFin s fun t => t.shape = Horton.fork T T := by
    ext t
    rw [hmem, Finset.mem_image]
  have hswap : ∀ p ∈ D, p.swap ∈ D := by
    rintro ⟨L, R⟩ h
    rw [hD] at h
    rw [Prod.swap_prod_mk, hD]
    exact ⟨h.2.1, h.1, by omega, h.2.2.2.2, h.2.2.2.1⟩
  have hdiag : (D.filter fun p => p.1 = p.2).card = if Even s then shapeCount (s / 2) T else 0 := by
    split_ifs with h
    · obtain ⟨a, rfl⟩ := h
      rw [shapeCount_eq_card]
      have : D.filter (fun p => p.1 = p.2) = (sizeFin ((a + a) / 2) fun t => t.shape = T).map
          ⟨fun t => (t, t), fun x y h => (Prod.mk.inj h).1⟩ := by
        ext ⟨L, R⟩
        simp only [Finset.mem_filter, hD, Finset.mem_map, mem_sizeFin]
        constructor
        · rintro ⟨⟨hL, -, hs, hc, -⟩, rfl⟩
          exact ⟨L, ⟨hL, by omega, hc⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hts, htc⟩, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨⟨ht, ht, by omega, htc, htc⟩, rfl⟩
      rw [this, Finset.card_map]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨L, R⟩ hLR (rfl : L = R)
      rw [hD] at hLR
      exact h ⟨L.leaves.sum, by omega⟩
  rw [shapeCount_eq_card, ← himage, ← hcard, ← hdiag]
  exact (card_add_card_diag node (fun {_ _ _ _} => node_eq_node_iff) D hswap).symm

private theorem sum_antidiagonal_shapeCount_eq (s : ℕ) (Tl Tr : Horton.Shape) :
    ∑ p ∈ Finset.antidiagonal s, shapeCount p.1 Tl * shapeCount p.2 Tr =
      ∑ i ∈ Finset.Icc (Horton.leafCount Tl) (s - Horton.leafCount Tr),
        shapeCount i Tl * shapeCount (s - i) Tr := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => shapeCount a Tl * shapeCount c Tr)]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i hi hi'
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi'
    rcases hi' with h | h
    · rw [shapeCount_eq_zero_of_lt h, zero_mul]
    · rw [shapeCount_eq_zero_of_lt (by omega : s - i < Horton.leafCount Tr), mul_zero]

-- The ninth statement of `counts_with_fixed_leafCount_or_shape`.
theorem shapeCount_of_leafCount_eq_one (s : ℕ) (T : Horton.Shape) (hT : Horton.leafCount T = 1)
    (hs : 1 ≤ s) : shapeCount s T = 1 := by
  rw [Horton.eq_leaf_of_leafCount_eq_one hT, shapeCount_leaf_eq_count, count_one_eq, ite_eq_left hs]

-- The tenth statement of `counts_with_fixed_leafCount_or_shape`, for every `s`.
theorem shapeCount_fork_of_ne (s : ℕ) {Tl Tr : Horton.Shape} (h : Tl ≠ Tr) :
    shapeCount s (Horton.fork Tl Tr) =
      ∑ i ∈ Finset.Icc (Horton.leafCount Tl) (s - Horton.leafCount Tr),
      shapeCount i Tl * shapeCount (s - i) Tr := by
  rw [shapeCount_fork_of_ne_antidiagonal s h, sum_antidiagonal_shapeCount_eq]

-- The eleventh statement of `counts_with_fixed_leafCount_or_shape`, for every `s`.
theorem shapeCount_fork_self (s : ℕ) (T : Horton.Shape) :
    (shapeCount s (Horton.fork T T) : ℚ) =
      (∑ i ∈ Finset.Icc (Horton.leafCount T) (s - Horton.leafCount T),
      (1 / 2 : ℚ) * shapeCount i T * shapeCount (s - i) T) +
      if Even s then (1 / 2 : ℚ) * shapeCount (s / 2) T else 0 := by
  have h := two_mul_shapeCount_fork_self s T
  rw [sum_antidiagonal_shapeCount_eq] at h
  have hq : (2 * shapeCount s (Horton.fork T T) : ℚ) =
      (∑ i ∈ Finset.Icc (Horton.leafCount T) (s - Horton.leafCount T),
        (shapeCount i T * shapeCount (s - i) T : ℚ)) +
      if Even s then (shapeCount (s / 2) T : ℚ) else 0 := by
    exact_mod_cast h
  have key : (shapeCount s (Horton.fork T T) : ℚ) =
      (1 / 2) * (2 * shapeCount s (Horton.fork T T)) := by
    ring
  rw [key, hq, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · split_ifs <;> ring

/-! ### Caterpillars -/

-- The twelfth statement of `counts_with_fixed_leafCount_or_shape`.
theorem caterpillarCount_two (s : ℕ) : caterpillarCount s 2 = s / 2 := by
  have h := two_mul_shapeCount_fork_self s Horton.leaf
  have h2 := two_mul_count_Icc s 2 le_rfl
  simp only [shapeCount_leaf_eq_count] at h
  simp only [Nat.reduceSub, Nat.reduceDiv, Finset.Icc_self, Finset.sum_singleton,
    show Even 2 by decide, and_true] at h2
  rw [caterpillarCount, show Horton.caterpillar 2 = Horton.fork Horton.leaf Horton.leaf from rfl,
    ← count_two]
  omega

private theorem caterpillarCount_succ_eq_sum_range (s n : ℕ) (hn : 2 ≤ n) :
    caterpillarCount s (n + 1) = ∑ a ∈ Finset.range s, caterpillarCount a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hne : Horton.caterpillar (k + 1) ≠ Horton.leaf := by
    intro h
    have := Horton.leafCount_caterpillar (k + 1) (by omega)
    rw [h, Horton.leafCount_leaf] at this
    omega
  rw [caterpillarCount,
    show Horton.caterpillar (k + 1 + 1) = Horton.fork (Horton.caterpillar (k + 1)) Horton.leaf
    from rfl, shapeCount_fork_of_ne_antidiagonal s hne]
  simp only [shapeCount_leaf_eq_count]
  exact sum_antidiagonal_mul_count_one (fun a => shapeCount a (Horton.caterpillar (k + 1))) s

-- The thirteenth statement of `counts_with_fixed_leafCount_or_shape`, for every `s`.
theorem caterpillarCount_eq_sum (s n : ℕ) (hn : 3 ≤ n) :
    caterpillarCount s n = ∑ i ∈ Finset.Icc (n - 1) (s - 1), caterpillarCount i (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [caterpillarCount_succ_eq_sum_range s m (by omega), Nat.add_sub_cancel]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i hi hi'
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi'
    rcases hi' with h | h
    · rw [caterpillarCount,
        shapeCount_eq_zero_of_lt (by rw [Horton.leafCount_caterpillar m (by omega)]; exact h)]
    · omega

private theorem caterpillarSeries_two_mul :
    caterpillarSeries 2 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) =
      (PowerSeries.X : PowerSeries ℚ) ^ 2 := by
  have e : ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) : PowerSeries ℚ) =
      1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    ring
  rw [e]
  ext s
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, caterpillarSeries, PowerSeries.coeff_mk, caterpillarCount_two]
  rcases s with _ | _ | _ | s
  · simp
  · simp
  · simp
  · have h : (s + 3) / 2 + s / 2 = (s + 2) / 2 + (s + 1) / 2 := by
      omega
    have hq : (((s + 3) / 2 : ℕ) : ℚ) + ((s / 2 : ℕ) : ℚ) =
        (((s + 2) / 2 : ℕ) : ℚ) + (((s + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast h
    simp only [show s + 1 + 1 + 1 = s + 3 by ring, show 1 ≤ s + 3 by omega, show 2 ≤ s + 3 by omega,
      show 3 ≤ s + 3 by omega, ite_true, show s + 3 - 1 = s + 2 by omega,
      show s + 3 - 2 = s + 1 by omega, show s + 3 - 3 = s by omega,
      show s + 3 ≠ 2 by omega, ite_false]
    linarith

private theorem caterpillarSeries_succ_mul (n : ℕ) (hn : 2 ≤ n) :
    caterpillarSeries (n + 1) * (1 - PowerSeries.X) = PowerSeries.X * caterpillarSeries n := by
  ext s
  rw [mul_sub, mul_one, map_sub]
  rcases s with _ | s
  · simp [caterpillarSeries, caterpillarCount_succ_eq_sum_range 0 n hn]
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_X_mul]
    simp only [caterpillarSeries, PowerSeries.coeff_mk]
    rw [caterpillarCount_succ_eq_sum_range (s + 1) n hn, caterpillarCount_succ_eq_sum_range s n hn,
      Finset.sum_range_succ]
    push_cast
    ring

-- The fourteenth statement of `counts_with_fixed_leafCount_or_shape`.
theorem caterpillarSeries_eq (n : ℕ) (hn : 2 ≤ n) :
    caterpillarSeries n =
      PowerSeries.X ^ n * ((1 - PowerSeries.X) ^ n * (1 + PowerSeries.X))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  induction n, hn using Nat.le_induction with
  | base => exact caterpillarSeries_two_mul
  | succ n hn ih =>
    calc caterpillarSeries (n + 1) * ((1 - PowerSeries.X) ^ (n + 1) * (1 + PowerSeries.X))
        = (caterpillarSeries (n + 1) * (1 - PowerSeries.X)) *
            ((1 - PowerSeries.X) ^ n * (1 + PowerSeries.X)) := by ring
      _ = PowerSeries.X *
            (caterpillarSeries n * ((1 - PowerSeries.X) ^ n * (1 + PowerSeries.X))) := by
          rw [caterpillarSeries_succ_mul n hn]
          ring
      _ = PowerSeries.X ^ (n + 1) := by
          rw [ih]
          ring
/-! ### The counts -/

/-- **Counts of rooted binary perfect phylogenies with fixed leaf number or tree shape.** A rooted
binary perfect phylogeny is a non-plane rooted binary tree (the two subtrees of each internal vertex
are unordered) whose leaves carry positive integers, their multiplicities; its sample size is the
sum of the multiplicities. Let $b_{s,n}$ be the number of perfect phylogenies with sample size $s$
and $n$ leaves, $N_{s,T}$ the number with sample size $s$ and unlabeled tree shape $T$, $|T|$ the
number of leaves of a shape $T$, and $g_{s,n} = N_{s,T}$ for the caterpillar shape $T$ with $n$
leaves (for $n = 1$ the one-leaf shape, and for $n \ge 2$ the shape whose root joins the caterpillar
shape with $n - 1$ leaves to a single leaf). In the ring of formal power series in $z$ with rational
coefficients, let $B_n(z) = \sum_{s \ge 0} b_{s,n} z^s$ and $G_n(z) = \sum_{s \ge 0} g_{s,n} z^s$;
there $1 - z$ and $(1 - z)^n (1 + z)$ have inverses, written $(1 - z)^{-1}$ and
$\big((1 - z)^n (1 + z)\big)^{-1}$. Then:

1. $b_{s,1} = 1$ for every $s \ge 1$;
2. for $s \ge n \ge 2$, $b_{s,n} = \sum_{j=1}^{n-1} \sum_{i=j}^{s-n+j} \tfrac12 b_{s-i,n-j}
   b_{i,j} + \tfrac12 b_{s/2,n/2} \mathbf{1}\{s, n \text{ both even}\}$, where the last term is
   $0$ unless $s$ and $n$ are both even;
3. $B_1(z) = z (1 - z)^{-1}$;
4. for $n \ge 2$, $B_n(z) = \sum_{j=1}^{n-1} \tfrac12 B_{n-j}(z) B_j(z) + \tfrac12 B_{n/2}(z^2)$,
   where the last term, the series $B_{n/2}$ with $z$ replaced by $z^2$, is present only for even
   $n$;
5. $b_{s,2} = \lfloor s/2 \rfloor$ for every $s \ge 0$;
6. $b_{s,3} = \lfloor (s-1)/2 \rfloor \lceil (s-1)/2 \rceil$ for every $s \ge 0$;
7. $b_{s,4} = (s-1)(s-3)(5s-1)/48$ for every odd $s \ge 5$;
8. $b_{s,4} = s(s-2)(5s-11)/48 + \tfrac12 \lfloor s/4 \rfloor$ for every even $s \ge 4$;
9. $N_{s,T} = 1$ for every shape $T$ with one leaf and every $s \ge 1$;
10. if $T$ is the shape whose root has subtrees of shapes $T_\ell \ne T_r$ and $s \ge |T|$, then
    $N_{s,T} = \sum_{i=|T_\ell|}^{s-|T_r|} N_{i,T_\ell} N_{s-i,T_r}$;
11. if $T$ is the shape whose root has two subtrees of the same shape $T_\ell = T_r$ and
    $s \ge |T|$, then $N_{s,T} = \sum_{i=|T_\ell|}^{s-|T_r|} \tfrac12 N_{i,T_\ell} N_{s-i,T_r} +
    \tfrac12 N_{s/2,T_\ell} \mathbf{1}\{s \text{ even}\}$, the last term being $0$ for odd $s$;
12. $g_{s,2} = \lfloor s/2 \rfloor$ for every $s \ge 0$;
13. $g_{s,n} = \sum_{i=n-1}^{s-1} g_{i,n-1}$ for $s \ge n \ge 3$;
14. $G_n(z) = z^n \big((1 - z)^n (1 + z)\big)^{-1}$ for every $n \ge 2$.

Source: [C. E. Shiff and N. A. Rosenberg, *Enumeration of rooted binary perfect phylogenies*
(Proposition 6, Corollaries 7–9 and Proposition 10 in §4; Propositions 11, 14 and 15 in
§5)][shiff2024enumeration], which gives statements 5, 6 and 12 for $s \ge 2$, $s \ge 3$ and
$s \ge 2$ respectively; the smaller values of $s$ are derived here. -/
theorem counts_with_fixed_leafCount_or_shape :
    (∀ s, 1 ≤ s → count s 1 = 1) ∧
    (∀ s n, 2 ≤ n → n ≤ s → (count s n : ℚ) =
      (∑ j ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc j (s - n + j),
        (1 / 2 : ℚ) * count (s - i) (n - j) * count i j) +
      if Even s ∧ Even n then (1 / 2 : ℚ) * count (s / 2) (n / 2) else 0) ∧
    countSeries 1 = PowerSeries.X * (1 - PowerSeries.X)⁻¹ ∧
    (∀ n, 2 ≤ n → countSeries n = (∑ j ∈ Finset.Icc 1 (n - 1),
      (1 / 2 : ℚ) • (countSeries (n - j) * countSeries j)) +
      if Even n then (1 / 2 : ℚ) • PowerSeries.expand 2 two_ne_zero (countSeries (n / 2))
      else 0) ∧
    (∀ s, count s 2 = s / 2) ∧
    (∀ s, (count s 3 : ℤ) = ⌊((s : ℚ) - 1) / 2⌋ * ⌈((s : ℚ) - 1) / 2⌉) ∧
    (∀ s, 5 ≤ s → Odd s → (count s 4 : ℚ) = (s - 1) * (s - 3) * (5 * s - 1) / 48) ∧
    (∀ s, 4 ≤ s → Even s →
      (count s 4 : ℚ) = s * (s - 2) * (5 * s - 11) / 48 + 1 / 2 * ((s / 4 : ℕ) : ℚ)) ∧
    (∀ s (T : Horton.Shape), Horton.leafCount T = 1 → 1 ≤ s → shapeCount s T = 1) ∧
    (∀ s (Tl Tr : Horton.Shape), Tl ≠ Tr → Horton.leafCount (Horton.fork Tl Tr) ≤ s →
      shapeCount s (Horton.fork Tl Tr) =
        ∑ i ∈ Finset.Icc (Horton.leafCount Tl) (s - Horton.leafCount Tr),
          shapeCount i Tl * shapeCount (s - i) Tr) ∧
    (∀ s (Tl Tr : Horton.Shape), Tl = Tr → Horton.leafCount (Horton.fork Tl Tr) ≤ s →
      (shapeCount s (Horton.fork Tl Tr) : ℚ) =
        (∑ i ∈ Finset.Icc (Horton.leafCount Tl) (s - Horton.leafCount Tr),
          (1 / 2 : ℚ) * shapeCount i Tl * shapeCount (s - i) Tr) +
        if Even s then (1 / 2 : ℚ) * shapeCount (s / 2) Tl else 0) ∧
    (∀ s, caterpillarCount s 2 = s / 2) ∧
    (∀ s n, 3 ≤ n → n ≤ s →
      caterpillarCount s n = ∑ i ∈ Finset.Icc (n - 1) (s - 1), caterpillarCount i (n - 1)) ∧
    (∀ n, 2 ≤ n → caterpillarSeries n =
      PowerSeries.X ^ n * ((1 - PowerSeries.X) ^ n * (1 + PowerSeries.X))⁻¹) :=
  ⟨count_one, fun s n hn hns => count_eq_sum s n hn hns, countSeries_one, countSeries_eq,
    count_two, count_three, fun s _ hs => count_four_of_odd s hs,
    fun s _ hs => count_four_of_even s hs,
    fun s T hT hs => shapeCount_of_leafCount_eq_one s T hT hs,
    fun s _ _ h _ => shapeCount_fork_of_ne s h,
    fun s Tl Tr h _ => by subst h; exact shapeCount_fork_self s Tl, caterpillarCount_two,
    fun s n hn _ => caterpillarCount_eq_sum s n hn, caterpillarSeries_eq⟩

end PerfectPhylogeny

end MathlibExt.Biology.Phylogenetics.TreeCount
