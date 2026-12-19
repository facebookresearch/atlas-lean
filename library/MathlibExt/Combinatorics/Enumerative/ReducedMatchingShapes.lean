/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import MathlibExt.Combinatorics.RandomChordCrossings

/-!
# Reduced shapes of ordered matchings

Number the vertices from zero. Two arcs that are separated by isolated vertices can become
consecutive members of a stack after those vertices are deleted. The level-five shape therefore
closes gaps in the vertex order *before* contracting stacks. A shape can have adjacent endpoints
even though the structure that realizes it cannot have an arc of length one.

## References

* [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures* (§§1–3)][reidys2009shapes].
-/

@[expose] public section

set_option autoImplicit false

namespace ReducedMatchingShape

/-- **Arc coordinates.** A pair $(i,j)\in\mathbb N^2$ represents an arc when $i<j$.
The ordering and the ambient vertex bound are imposed when selecting arcs, not on the pair type.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, diagram convention)][reidys2009shapes]. -/
abbrev Arc := ℕ × ℕ

/-- **Diagram data on an ordered vertex set.** A diagram record consists of a length $n$ and
an arc set $A\subseteq\mathbb N^2$. The intended vertices are $0,\ldots,n-1$, including isolates.
The record itself does not enforce bounds, orientation or disjointness of endpoints.

Source: introduced here for the diagrams of [C. M. Reidys and R. R. Wang,
*Shapes of RNA pseudoknot structures* (§1, diagram convention)][reidys2009shapes]. -/
structure Diagram where
  size : ℕ
  arcs : Finset Arc
  deriving DecidableEq

/-- **Endpoints of an arc set.** For a finite set $A$ of pairs, the endpoint set is
$E(A)=\{i:(i,j)\in A\}\cup\{j:(i,j)\in A\}$.

Source: introduced here for vertex deletion and relabeling. -/
def endpoints (a : Finset Arc) : Finset ℕ := a.image Prod.fst ∪ a.image Prod.snd

/-- **Disjoint endpoints.** For all distinct $(i,j),(p,q)\in A$, the sets $\{i,j\}$ and
$\{p,q\}$ are disjoint. On oriented arcs this is the degree-at-most-one condition.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, definition of diagrams)][reidys2009shapes]. -/
abbrev IsPartialMatching (a : Finset Arc) : Prop :=
  ∀ p ∈ a, ∀ q ∈ a, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- **Crossing arcs.** The pairs $(i,j)$ and $(p,q)$ cross if $i<p<j<q$ or $p<i<q<j$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, crossing arcs)][reidys2009shapes]. -/
abbrev Cross (p q : Arc) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

open MathlibExt.Combinatorics.RandomChordCrossings in
/-- **Crossing of chord endpoint pairs.** For two chords with increasing natural-number endpoints
$(i,j)$ and $(p,q)$, the endpoint pairs cross exactly when the chords interleave, that is,
$i<p<j<q$ or $p<i<q<j$.

Source: derived here. -/
theorem cross_iff_interleaved (u v : Chord ℕ) :
    Cross (u.left, u.right) (v.left, v.right) ↔ Interleaved u v := Iff.rfl

/-- **Avoidance of a crossing of size $k$.** No subset of $A$ of cardinality $k$ has every two
distinct members crossing. For oriented arcs, sorting such a subset by left endpoint gives
$i_1<\cdots<i_k<j_1<\cdots<j_k$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, definition of a crossing of prescribed size)][reidys2009shapes]. -/
abbrev Noncrossing (k : ℕ) (a : Finset Arc) : Prop :=
  ∀ t ∈ a.powersetCard k, ¬ (∀ p ∈ t, ∀ q ∈ t, p ≠ q → Cross p q)

/-- **Inward step in a stack.** From $(i,j)$ the candidate for the next inner arc is
$(i+1,\max(j-1,0))$; it need not belong to the diagram or be oriented.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, definition of a stack)][reidys2009shapes]. -/
def inside (p : Arc) : Arc := (p.1 + 1, p.2 - 1)

/-- **Innermost arcs.** Retain precisely those $(i,j)\in A$ whose inward neighbor is not in $A$.
On oriented matchings this selects one arc from each maximal stack.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, core map preceding the level-five shape definition)][reidys2009shapes]. -/
def stackEnds (a : Finset Arc) : Finset Arc := a.filter fun p => inside p ∉ a

/-- **Minimum stack size.** For every innermost arc $(i,j)$ and every $0\le h<\sigma$,
require $h\le i$ and $(i-h,j+h)\in A$. Thus each maximal stack has at least $\sigma$ members.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, stack size and canonical structures)][reidys2009shapes]. -/
abbrev Canonical (σ : ℕ) (a : Finset Arc) : Prop :=
  ∀ p ∈ stackEnds a, ∀ j ∈ Finset.range σ, j ≤ p.1 ∧ (p.1 - j, p.2 + j) ∈ a

/-- **Singleton stacks.** An arc set $A$ is reduced when every arc is innermost, so no two
members of $A$ are consecutive in a stack.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, cores and level-five shapes)][reidys2009shapes]. -/
abbrev Reduced (a : Finset Arc) : Prop := stackEnds a = a

/-- **Number of short arcs.** Count $m(A)=|\{(i,j)\in A:j=i+1\}|$ in the current vertex order.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, definition of a 1-arc)][reidys2009shapes]. -/
def shortArcs (a : Finset Arc) : ℕ := (a.filter fun p => p.2 = p.1 + 1).card

/-- **Rank in the retained order.** For finite $S\subseteq\mathbb N$ and a label $i$, set
$r_S(i)=|\{j\in S:j<i\}|$. On $S$ this numbers the surviving vertices from zero.

Source: introduced here for order-preserving relabeling. -/
def newLabel (s : Finset ℕ) (i : ℕ) : ℕ := (s.filter (· < i)).card

/-- **Relabeling along a retained vertex set.** From $S$ and $A$ form the diagram of length
$|S|$ with pairs $(r_S(i),r_S(j))$ for $(i,j)\in A$, where $r_S(i)=|\{v\in S:v<i\}|$.

Source: introduced here for the core and deletion maps. -/
def relabel (s : Finset ℕ) (a : Finset Arc) : Diagram :=
  ⟨s.card, a.image fun p => (newLabel s p.1, newLabel s p.2)⟩

/-- **Deletion of isolated vertices.** For a diagram $(n,A)$ retain exactly the endpoints
$E(A)$ and relabel every arc in their increasing order. The result has $|E(A)|$ vertices.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, definition of the level-five shape)][reidys2009shapes]. -/
def deleteIsolates (d : Diagram) : Diagram := relabel (endpoints d.arcs) d.arcs

/-- **Core of an ordered diagram.** Keep only the innermost arc of each maximal stack in $A$.
Retain the endpoints of these arcs and all original isolates in $\{0,\ldots,n-1\}$, then rank
the surviving vertices from left to right.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, core map preceding the level-five shape definition)][reidys2009shapes]. -/
def core (d : Diagram) : Diagram :=
  let a := stackEnds d.arcs
  relabel ((Finset.range d.size \ endpoints d.arcs) ∪ endpoints a) a

/-- **Level-five shape.** Given $D$, delete its isolated vertices and relabel; take the core of
that new diagram. In particular the stacks contracted in this step are found after deletion.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, definition of the level-five shape)][reidys2009shapes]. -/
def shape (d : Diagram) : Diagram := core (deleteIsolates d)

/-- **Oriented arcs with a length bound.** The allowed pairs are $(i,j)$ with
$0\le i<j<n$ and $j-i\ge g$ for the specified minimum length $g$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, arc length)][reidys2009shapes]. -/
def allowedArcs (n gap : ℕ) : Finset Arc :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun p => p.1 < p.2 ∧ gap ≤ p.2 - p.1

/-- **Partial matchings with a crossing and length bound.** Take all sets of pairs
$0\le i<j<n$ with $j-i\ge g$, disjoint endpoints between distinct arcs, and no $k$ pairwise
crossing arcs. Isolated vertices are permitted.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, diagrams and crossing and length restrictions)][reidys2009shapes]. -/
def diagrams (k n gap : ℕ) : Finset (Finset Arc) :=
  ((allowedArcs n gap).powerset).filter fun a => IsPartialMatching a ∧ Noncrossing k a

/-- **Perfect matchings without a $k$-crossing.** Take the partial matchings on $n$ ordered
vertices without $k$ mutually crossing arcs in which every vertex is an endpoint. Length-one
arcs are permitted.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, definition of a matching)][reidys2009shapes]. -/
def matchings (k n : ℕ) : Finset (Finset Arc) :=
  (diagrams k n 1).filter fun a => endpoints a = Finset.range n

/-- **Reduced matching shapes.** Take the $k$-noncrossing perfect matchings on $n$ ordered
vertices for which every maximal stack consists of one arc. There is no ban on length-one arcs.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, level-five shapes and the proof of Theorem 3.1)][reidys2009shapes]. -/
def shapes (k n : ℕ) : Finset (Finset Arc) := (matchings k n).filter Reduced

/-- **Canonical structures at fixed length.** On $n$ ordered vertices take the $k$-noncrossing
partial matchings whose arcs all have length at least two and whose maximal stacks all have
at least $\sigma$ arcs. Both restrictions refer to the original order.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§1, definition of a canonical RNA structure)][reidys2009shapes]. -/
def structures (k σ n : ℕ) : Finset (Finset Arc) := (diagrams k n 2).filter (Canonical σ)

/-- **Shapes realized at a fixed length.** Form the image of all $k$-noncrossing,
$\sigma$-canonical structures on exactly $n$ vertices under the level-five shape map. Equal
shapes are identified even when they come from different structures.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, definition preceding Theorem 3.2)][reidys2009shapes]. -/
def realized (k σ n : ℕ) : Finset Diagram :=
  (structures k σ n).image fun a => shape ⟨n, a⟩

/-- **Perfect matching count.** The number $f_k(2n,0)$ counts $k$-noncrossing perfect
matchings on $2n$ vertices, so the index $n$ counts arcs.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, definition of the matching series)][reidys2009shapes]. -/
def matchingCount (k n : ℕ) : ℕ := (matchings k (2 * n)).card

/-- **Matchings counted by short arcs.** The number $g_k(n,m)$ counts $k$-noncrossing
perfect matchings on $2n$ vertices with exactly $m$ length-one arcs.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, Lemma 2.2)][reidys2009shapes]. -/
def markedMatchingCount (k n m : ℕ) : ℕ :=
  ((matchings k (2 * n)).filter fun a => shortArcs a = m).card

/-- **Shapes counted by short arcs.** The number $i_k(n,m)$ counts reduced $k$-noncrossing
perfect matchings on $2n$ vertices with exactly $m$ length-one arcs.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, definition of the bivariate shape series)][reidys2009shapes]. -/
def markedShapeCount (k n m : ℕ) : ℕ :=
  ((shapes k (2 * n)).filter fun a => shortArcs a = m).card

/-- **Shapes counted by arcs.** The number $i_k(n)$ counts all reduced $k$-noncrossing
perfect matchings with $n$ arcs, regardless of the number of short arcs.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorem 3.1)][reidys2009shapes]. -/
def shapeCount (k n : ℕ) : ℕ := (shapes k (2 * n)).card

/-- **Shapes counted by ambient length.** The number $\mathrm{lv}^5_{k,\sigma}(n)$ counts
distinct level-five shapes of $k$-noncrossing, $\sigma$-canonical structures of length $n$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorem 3.2)][reidys2009shapes]. -/
def realizedCount (k σ n : ℕ) : ℕ := (realized k σ n).card

private theorem newLabel_range {n i : ℕ} (hi : i ≤ n) : newLabel (Finset.range n) i = i := by
  have h : (Finset.range n).filter (· < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hj => ⟨lt_of_lt_of_le hj hi, hj⟩⟩
  simp [newLabel, h]

private theorem relabel_range {a : Finset Arc} {n : ℕ} (ha : endpoints a ⊆ Finset.range n) :
    relabel (Finset.range n) a = ⟨n, a⟩ := by
  have h (p : Arc) (hp : p ∈ a) :
      (newLabel (Finset.range n) p.1, newLabel (Finset.range n) p.2) = p := by
    have hl := ha (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    have hr := ha (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))
    exact Prod.ext (newLabel_range (Finset.mem_range.mp hl).le)
      (newLabel_range (Finset.mem_range.mp hr).le)
  simp only [relabel, Finset.card_range, Diagram.mk.injEq, true_and]
  exact (Finset.image_congr h).trans Finset.image_id'

/-- **Deletion fixes a diagram without isolates.** If the endpoints of $D$ are exactly
$0,\ldots,n-1$, where $n$ is its length, deleting isolates leaves $D$ unchanged.

Source: derived here. -/
theorem deleteIsolates_eq_self {d : Diagram} (h : endpoints d.arcs = Finset.range d.size) :
    deleteIsolates d = d := by
  rw [deleteIsolates, h]
  exact relabel_range h.subset

/-- **Reduced diagrams without isolates are fixed.** If the endpoints of $D$ fill its vertex
set $\{0,\ldots,n-1\}$ and all its arcs are innermost, the level-five shape of $D$ equals $D$.

Source: derived here. -/
theorem shape_eq_self {d : Diagram} (h : endpoints d.arcs = Finset.range d.size)
    (hr : Reduced d.arcs) : shape d = d := by
  rw [shape, deleteIsolates_eq_self h]
  simp only [core, hr, h, Finset.sdiff_self, Finset.empty_union]
  exact relabel_range h.subset

/-- **Membership among realized shapes.** A diagram $D$ belongs to the set of realized shapes
at $(k,\sigma,n)$ exactly when some $k$-noncrossing, $\sigma$-canonical structure on $n$
vertices has shape $D$.

Source: derived here. -/
theorem mem_realized {k σ n : ℕ} {d : Diagram} :
    d ∈ realized k σ n ↔ ∃ a ∈ structures k σ n, shape ⟨n, a⟩ = d := Finset.mem_image

end ReducedMatchingShape
