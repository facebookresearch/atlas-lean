/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Ropes

A rope represents a sequence by a binary tree: each leaf holds a chunk of consecutive elements,
each internal node stores a cached length and a cached height, and the represented sequence is
the concatenation of the leaf chunks from left to right. This file defines the tree type, the
represented sequence, the structural height, the cached values read at the root, the
well-formedness condition for a chunk bound `B` (correct caches, chunks of between one and `B`
elements, sibling heights differing by at most one), and concatenation, which builds one node.
It proves nothing about these definitions and makes no complexity claims.

## References

* [H.-J. Boehm, R. Atkinson and M. Plass, *Ropes: an Alternative to Strings*][boehm1995ropes]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

/-- **Rope tree.** For a type $\alpha$, a rope tree over $\alpha$ is either a leaf holding a list
of elements of $\alpha$ (its chunk), or an internal node made of two natural numbers $n$ and $h$
(its cached length and cached height) and two rope trees (its left and right children).

The type does not require the cached values to be correct, nor the chunks to be nonempty or of
bounded length; `Rope.WellFormed` states these conditions.

Source: [H.-J. Boehm, R. Atkinson and M. Plass, *Ropes: an Alternative to Strings*
(section "An alternative", pp. 1316-1317, Figure 1)][boehm1995ropes] (not read; unverified),
for the tree shape (leaves and concatenation nodes) and the length stored at a node. The cached
height is this type's choice, not the source's (not read; unverified). -/
inductive Rope (α : Type u) where
  | leaf (chunk : List α) : Rope α
  | node (length height : Nat) (left right : Rope α) : Rope α
deriving DecidableEq, Repr

namespace Rope

variable {α : Type u}

/-- **Sequence represented by a rope.** The sequence represented by a leaf is its chunk, and the
sequence represented by an internal node is the sequence represented by its left child followed
by the sequence represented by its right child. So the represented sequence is the concatenation
of the leaf chunks from left to right.

Source: [H.-J. Boehm, R. Atkinson and M. Plass, *Ropes: an Alternative to Strings*
(section "An alternative", p. 1317, Figure 1)][boehm1995ropes] (not read; unverified). -/
def toList : Rope α → List α
  | leaf chunk => chunk
  | node _ _ left right => toList left ++ toList right

/-- **Height of a rope.** The height of a leaf is $0$, and the height of an internal node with
children $\ell$ and $r$ is $\max(\operatorname{height}(\ell), \operatorname{height}(r)) + 1$,
whatever the node's cached height. -/
def height : Rope α → Nat
  | leaf _ => 0
  | node _ _ left right => max (height left) (height right) + 1

/-- **Cached length of a rope.** The cached length of a leaf is the number of elements of its
chunk, and the cached length of an internal node is the length value stored at that node, read
off the root without visiting the children. -/
def cachedLength : Rope α → Nat
  | leaf chunk => chunk.length
  | node length _ _ _ => length

/-- **Cached height of a rope.** The cached height of a leaf is $0$, and the cached height of an
internal node is the height value stored at that node, read off the root without visiting the
children. -/
def cachedHeight : Rope α → Nat
  | leaf _ => 0
  | node _ height _ _ => height

/-- **Rope.** Fix a natural number $B$, the chunk bound. A rope tree over a type $\alpha$ is
either a leaf holding a list of elements of $\alpha$ (its chunk), or an internal node storing two
natural numbers $n$ and $h$ (its cached length and cached height) and two rope trees $\ell$ and
$r$ (its children). Write $L(t)$ for the sequence a rope tree $t$ represents (the chunk of a
leaf; $L(\ell)$ followed by $L(r)$ for a node), $|L(t)|$ for its length, and $\operatorname{ht}(t)$
for the height of $t$ (zero for a leaf, $\max(\operatorname{ht}(\ell), \operatorname{ht}(r)) + 1$
for a node).

A rope tree is well formed for $B$, a rope with chunk bound $B$, when:

- a leaf: its chunk is nonempty and has at most $B$ elements;
- an internal node with cached length $n$, cached height $h$ and children $\ell$ and $r$:
  $\ell$ and $r$ are well formed for $B$, the caches are correct, that is
  $n = |L(\ell)| + |L(r)|$ and $h = \max(\operatorname{ht}(\ell), \operatorname{ht}(r)) + 1$,
  and the heights of the children differ by at most one, that is
  $\operatorname{ht}(\ell) \le \operatorname{ht}(r) + 1$ and
  $\operatorname{ht}(r) \le \operatorname{ht}(\ell) + 1$.

So every leaf chunk holds between $1$ and $B$ elements, and every node caches the length of the
sequence it represents and its own height. For $B = 0$ no rope tree is well formed.

Source: [H.-J. Boehm, R. Atkinson and M. Plass, *Ropes: an Alternative to Strings*
(pp. 1317-1318)][boehm1995ropes] (not read; unverified), for the tree of leaves and
concatenation nodes, the represented sequence, the length cached at a node and the nonempty
leaves. The chunk bound $B$, the cached height and the height-balance condition are this
definition's choices, not the source's; the source's balance condition compares a rope's length
with Fibonacci numbers (section "Rebalancing", p. 1319) (not read; unverified). -/
def WellFormed (B : Nat) : Rope α → Prop
  | leaf chunk => chunk ≠ [] ∧ chunk.length ≤ B
  | node length height left right =>
      WellFormed B left ∧ WellFormed B right ∧
        length = (toList left).length + (toList right).length ∧
        height = max (Rope.height left) (Rope.height right) + 1 ∧
        Rope.height left ≤ Rope.height right + 1 ∧ Rope.height right ≤ Rope.height left + 1

/-- **Concatenation of ropes.** The concatenation of rope trees $\ell$ and $r$ is the internal
node with children $\ell$ and $r$, cached length $c_L(\ell) + c_L(r)$ and cached height
$\max(c_H(\ell), c_H(r)) + 1$, where $c_L$ and $c_H$ are the cached length and cached height read
off a root (for a leaf, the number of elements of its chunk and $0$). It creates exactly one node
and reads only the values at the two roots, whatever the lengths of $\ell$ and $r$; it does not
rebalance.

Source: [H.-J. Boehm, R. Atkinson and M. Plass, *Ropes: an Alternative to Strings*
(section "Concatenation", p. 1318)][boehm1995ropes] (not read; unverified). This definition is
the source's general case of concatenation and leaves out its special cases for short leaves;
the cached height it computes is this definition's choice, not the source's
(not read; unverified). -/
def concat (left right : Rope α) : Rope α :=
  node (cachedLength left + cachedLength right) (max (cachedHeight left) (cachedHeight right) + 1)
    left right

end Rope

end Cslib.Algorithms.Lean
