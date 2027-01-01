/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Circular.ZMod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Noncrossing colored diagrams, trees and dissections

Blocks and the slots within each block carry their natural cyclic orders. Vertex labels and
color names are separate: an isomorphism of colored trees fixes the colors, and a rotation
of a polygon carries its marked face without permuting its colors.

## References

- [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
  (§§2–4)][marsh2013circularv5] (version used for numbering).
- [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
  (Advances in Applied Mathematics 54, pp. 11–26)][marsh2014circular] (journal edition).
-/

@[expose] public section

namespace NoncrossingColoredDiagrams

/-- **Crossing chords.** The chords `ab` and `cd` cross if `c` is strictly between `a` and
`b` in cyclic order and `d` strictly between `b` and `a`, or conversely with `c,d` exchanged.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, noncrossing RNA diagrams)][marsh2013circularv5]. -/
def ChordsCross {n : ℕ} (a b c d : Fin n) : Prop :=
  (sbtw a c b ∧ sbtw b d a) ∨ (sbtw a d b ∧ sbtw b c a)

/-- **Color matchings.** Each of `m` colors acts by an involution on `k` vertices. A
transposition pairs its endpoints; a fixed point is an unused slot. The actions of distinct
colors need not be distinct.
The matchings alone need not form a tree.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, color actions and RNA diagrams)][marsh2013circularv5]. -/
@[ext] structure ColorMatchings (k m : ℕ) where
  act : Fin m → Equiv.Perm (Fin k)
  involutive : ∀ c, Function.Involutive (act c)

/-- **Underlying simple graph.** Distinct vertices `x,y` are adjacent exactly when some
color sends `x` to `y`.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2 and the proof of Theorem 3.1)][marsh2013circularv5]. -/
def ColorMatchings.graph {k m : ℕ} (M : ColorMatchings k m) : SimpleGraph (Fin k) where
  Adj x y := x ≠ y ∧ ∃ c, M.act c x = y
  symm := ⟨by
    rintro x y ⟨h, c, rfl⟩
    exact ⟨h.symm, c, M.involutive c x⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Boundary slot.** Color `c < m` in block `x < k` has index `x * m + c` among the
`k * m` slots, starting at zero.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, clockwise ordering of blocks and symbols)][marsh2013circularv5]. -/
def slot {k m : ℕ} (x : Fin k) (c : Fin m) : Fin (k * m) :=
  finProdFinEquiv (x, c)

/-- **Connected noncrossing diagram.** The matchings on `k` blocks with `m` slots per block
have connected underlying graph. No two occupied slots give crossing chords between their
respective same-color partner slots.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, connected noncrossing RNA diagrams)][marsh2013circularv5]. -/
@[ext] structure Diagram (k m : ℕ) extends ColorMatchings k m where
  connected : toColorMatchings.graph.Connected
  noncrossing : ∀ c d x y, act c x ≠ x → act d y ≠ y →
    ¬ ChordsCross (slot x c) (slot (act c x) c) (slot y d) (slot (act d y) d)

/-- **Labeled colored tree.** A family of `m` matchings on `Fin k` whose graph is a tree;
if two colors send a vertex to the same *different* vertex, they coincide. Each color thus
occurs at most once at a vertex and an edge has only one color.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, labeled edge-colored trees)][marsh2013circularv5]. -/
@[ext] structure ColoredTree (k m : ℕ) extends ColorMatchings k m where
  tree : toColorMatchings.graph.IsTree
  separate : ∀ c d x, act c x ≠ x → act c x = act d x → c = d

instance {k m : ℕ} : Finite (ColorMatchings k m) :=
  Finite.of_injective ColorMatchings.act fun _ _ => ColorMatchings.ext

instance {k m : ℕ} : Finite (Diagram k m) :=
  Finite.of_injective (fun T : Diagram k m => T.act) fun _ _ => Diagram.ext

instance {k m : ℕ} : Finite (ColoredTree k m) :=
  Finite.of_injective (fun T : ColoredTree k m => T.act) fun _ _ => ColoredTree.ext

/-- **Circular order.** Compose the color involutions of the tree, applying color `0` first
and `m − 1` last (the empty composition is the identity).

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, definition preceding Lemma 2.1)][marsh2013circularv5]. -/
def ColoredTree.circularOrder {k m : ℕ} (T : ColoredTree k m) : Equiv.Perm (Fin k) :=
  (List.finRange m).foldl (fun p c => p.trans (T.act c)) (Equiv.refl _)

/-- **Descending trees.** Labeled colored trees whose circular order is the inverse of the
cyclic successor `finRotate k`, including the identity for `k = 1`.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Theorem 3.1(II)(b) and Remark 3.3(2))][marsh2013circularv5]. -/
abbrev DescendingTree (k m : ℕ) :=
  {T : ColoredTree k m // T.circularOrder = (finRotate k).symm}

/-- **Color-preserving relabeling.** A permutation `p` intertwines trees `T,U` if
`p (T.act c x) = U.act c (p x)` for every color and vertex, fixed slots included.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2 and Remark 3.3(3))][marsh2013circularv5]. -/
def ColoredTree.Respects {k m : ℕ} (T U : ColoredTree k m) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ c x, p (T.act c x) = U.act c (p x)

/-- **Vertex-rooted colored trees.** Pairs of a labeled tree and a root vertex, modulo
color-preserving vertex permutations that carry the first root to the second.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Remark 3.3(3) and Corollary 3.4)][marsh2013circularv5]. -/
def RootedTree (k m : ℕ) := Quot fun A B : ColoredTree k m × Fin k =>
  ∃ p : Equiv.Perm (Fin k), A.1.Respects B.1 p ∧ p A.2 = B.2

/-- **Side colors.** A partial assignment of `m` colors to unordered pairs of the `n`
polygon vertices. `none` denotes an absent segment; no dissection conditions are imposed here.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, diagonal-colored angulations)][marsh2013circularv5]. -/
abbrev SideColors (n m : ℕ) := Sym2 (Fin n) → Option (Fin m)

/-- **Face vertex set.** `F` is inclusion-maximal among sets for which no segment joining
two members crosses a segment assigned a color by `s`.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, polygon dissections)][marsh2013circularv5]. -/
def IsFace {n m : ℕ} (s : SideColors n m) (F : Finset (Fin n)) : Prop :=
  Maximal (fun A : Finset (Fin n) => ∀ a ∈ A, ∀ b ∈ A, ∀ c d,
    (s s(c, d)).isSome → ¬ ChordsCross a b c d) F

/-- **Clockwise face coloring.** `F` is exactly the image of an injective `m`-term list
of vertices. Every increasing triple occurs in strict cyclic order, and the side from
vertex `i` to its cyclic successor has color `i`.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, clockwise side colors)][marsh2013circularv5]. -/
def FaceColors {n m : ℕ} (s : SideColors n m) (F : Finset (Fin n)) : Prop :=
  ∃ v : Fin m → Fin n, Function.Injective v ∧ (∀ x, x ∈ F ↔ ∃ i, v i = x) ∧
    (∀ i j l, i < j → j < l → sbtw (v i) (v j) (v l)) ∧
    ∀ i, s s(v i, v (finRotate m i)) = some i

/-- **Polygon size.** The boundary size parameter is `(m − 2) * k + 2`, with subtraction
in the natural numbers.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, polygon size)][marsh2013circularv5]. -/
abbrev polygonSize (k m : ℕ) := (m - 2) * k + 2

/-- **Face-rooted labeled dissection.** On the polygon of size `(m − 2) * k + 2`, no loop
is present, every boundary side is present, and no present segments cross. There are exactly
`k` faces; all satisfy `FaceColors` and the chosen root is one of them.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§2, rooted diagonal-colored angulations)][marsh2013circularv5]. -/
structure RootedDissection (k m : ℕ) where
  side : SideColors (polygonSize k m) m
  noLoops : ∀ a, side s(a, a) = none
  boundary : ∀ a, (side s(a, finRotate _ a)).isSome
  noncrossing : ∀ a b c d, (side s(a, b)).isSome → (side s(c, d)).isSome →
    ¬ ChordsCross a b c d
  faceCount : Nat.card {F // IsFace side F} = k
  coloring : ∀ F, IsFace side F → FaceColors side F
  root : Finset (Fin (polygonSize k m))
  rootFace : IsFace side root

/-- **Rotation of rooted dissections.** A single cyclic shift by `t` transports every
unordered pair's optional color from `A` to `B` and carries membership in `A.root` to
membership in `B.root`.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Corollary 3.6(b))][marsh2013circularv5]. -/
def RootedDissection.IsRotation {k m : ℕ} (A B : RootedDissection k m) : Prop :=
  ∃ t : Fin (polygonSize k m), (∀ a b,
    B.side s(finCycle t a, finCycle t b) = A.side s(a, b)) ∧
    ∀ a, finCycle t a ∈ B.root ↔ a ∈ A.root

/-- **Rooted angulations up to rotation.** Two face-rooted colored dissections are identified
when one cyclic shift carries the side colors and root of one to those of the other.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Corollary 3.6(b))][marsh2013circularv5]. -/
def RootedAngulation (k m : ℕ) := Quot (@RootedDissection.IsRotation k m)

/-- **Two-color component.** `x` is reachable from `a` by zero or more applications of
color `i` or `j`.
The source takes a maximal two-color chain in a tree; reachability here is defined for any
color matchings.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(§4, maximal chains preceding Definition 4.1)][marsh2013circularv5]. -/
def ColorMatchings.OnChain {k m : ℕ} (T : ColorMatchings k m) (i j : Fin m) (a x : Fin k) : Prop :=
  Relation.ReflTransGen (fun u v => T.act i u = v ∨ T.act j u = v) a x

/-- **Direction of induction.** Right selects the second color's involution and left the
first when relabeling chain edges.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Definition 4.1)][marsh2013circularv5]. -/
inductive Turn where
  | right
  | left
  deriving DecidableEq

/-- **One whole-chain move on color matchings.** Let `p` be the action of `j` for a right turn,
of `i` for a left turn. On the `i,j` component of `a`, the new actions of `i,j` are respectively
`p ∘ T.act j ∘ p` and `p ∘ T.act i ∘ p`. All other colors there and every entry outside the
component stay unchanged. When `i = j`, the move is the identity: conjugating an involution by
itself leaves it unchanged.

Marsh and Schroll define the move on labeled colored trees for `i < j`. The relation here
also admits arbitrary color matchings and does not require the colors to be ordered.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Definition 4.1)][marsh2013circularv5]. -/
def ColorMatchings.TurnsTo {k m : ℕ} (T U : ColorMatchings k m) (dir : Turn) (i j : Fin m)
    (a : Fin k) : Prop := by
  classical
  let p := T.act (match dir with | .right => j | .left => i)
  exact ∀ c x, U.act c x = if T.OnChain i j a x then
    (if c = i then p (T.act j (p x)) else if c = j then p (T.act i (p x)) else T.act c x)
    else T.act c x

/-- **Adjacent-color step.** A single left or right turn at some vertex with colors `i,j`
such that `j.val = i.val + 1`; the colors do not wrap around.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Definitions 4.1 and 4.4)][marsh2013circularv5]. -/
def ColoredTree.Step {k m : ℕ} (T U : ColoredTree k m) : Prop :=
  ∃ (dir : Turn) (i j : Fin m) (a : Fin k), j.val = i.val + 1 ∧
    T.toColorMatchings.TurnsTo U.toColorMatchings dir i j a

/-- **Induction equivalence.** The reflexive transitive closure of adjacent-color steps on
labeled colored trees: zero or more directed steps.

Source: [B. Marsh and S. Schroll, *A circular order on edge-coloured trees and RNA m-diagrams*
(Definition 4.4)][marsh2013circularv5]. -/
abbrev ColoredTree.InductionEquivalent {k m : ℕ} := Relation.ReflTransGen (@ColoredTree.Step k m)

end NoncrossingColoredDiagrams
