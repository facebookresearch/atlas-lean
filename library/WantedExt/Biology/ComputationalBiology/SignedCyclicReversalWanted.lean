/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Signed cyclic reversal distance and Euler genus

A signed cyclic permutation determines an embedding scheme of a graph with two vertices
and parallel edges. A face is a component of the boundary formed by joining the sides of
edge bands to the intervening arcs at the vertices. The Euler-genus lower bound concerns
cyclic, not linear, reversals. We state the lower bound, not the conditions for equality.

Source: N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed
reversal distance*, GD 2023, LNCS 14465, 95–109,
<https://doi.org/10.1007/978-3-031-49272-3_7>. For the notation, see the authors' version
<https://arxiv.org/abs/2308.10666v3>, §§2.1–2.4 and §4.1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SignedCyclicReversal

open Cslib.Bioinformatics.Rearrangement.SortingByReversals (srevBlock)

/-- A representative of a signed cyclic order on `n` labels. `order` sends positions to labels,
and `negative` specifies the sign of a label, not of a position. Reading starts at position zero;
choosing a different start gives a representative of the same cyclic order. -/
structure SignedOrder (n : ℕ) where
  order : Equiv.Perm (Fin n)
  negative : Fin n → Bool

namespace SignedOrder

variable {n : ℕ}

/-- Signed labels `1, …, n` in the order given by the representative. -/
def word (p : SignedOrder n) : List ℤ :=
  List.ofFn fun i : Fin n =>
    let j := p.order i
    let a : ℤ := (j.val : ℤ) + 1
    if p.negative j then -a else a

/-- The positive identity order: `1, …, n` in that cyclic order, all with positive sign. -/
def identity (n : ℕ) : SignedOrder n := ⟨1, fun _ => false⟩

/-- `q` is a change of the starting position of `p`, or of its flip. A flip reverses the
cyclic order and negates all signs. -/
def IsEquivalent (p q : SignedOrder n) : Prop :=
  ∃ k : ℕ, q.word = p.word.rotate k ∨
    q.word = (p.word.reverse.map fun x => -x).rotate k

/-- A single signed cyclic reversal. Choose a starting position so the nonempty interval
can be written as an ordinary inclusive block, reverse and negate it, then forget the cut.
A rotation is not itself counted as a reversal. -/
def ReversalStep (p q : SignedOrder n) : Prop :=
  ∃ (k i j l : ℕ),
    i ≤ j ∧ j < (p.word.rotate k).length ∧
      q.word = (srevBlock (p.word.rotate k) i j).rotate l

/-- A path of precisely `k` cyclic reversals, beginning at `p` up to rotation and flip and
ending at the positive identity up to rotation and flip. -/
def HasSortingPath (p : SignedOrder n) (k : ℕ) : Prop :=
  ∃ path : Fin (k + 1) → SignedOrder n,
    p.IsEquivalent (path 0) ∧ (identity n).IsEquivalent (path (Fin.last k)) ∧
      ∀ i : Fin k, (path i.castSucc).ReversalStep (path i.succ)

/-- Cyclic reversal distance to the positive identity: the least length of a sorting path,
with value infinity if there is no path. Endpoints may be flipped at no cost. -/
noncomputable def reversalDistance (p : SignedOrder n) : ℕ∞ :=
  sInf {d | ∃ k : ℕ, d = (k : ℕ∞) ∧ p.HasSortingPath k}

/-- An endpoint of one side of an edge band: vertex, edge label, and whether that endpoint
is after the edge in the local cyclic order. -/
abbrev BoundaryEnd (n : ℕ) := Bool × Fin n × Bool

/-- Rotation of the incident edges: the positive identity order at the first vertex
(`false`) and the mirror of the input cyclic order at the second (`true`). -/
def rotation (p : SignedOrder n) (vertex : Bool) : Equiv.Perm (Fin n) :=
  if vertex then (p.order.symm.trans (finRotate n).symm).trans p.order else finRotate n

/-- Follow an edge-band side to its other endpoint. An untwisted band pairs opposite local
sides at its ends; a negative signature reverses that pairing. -/
def acrossBand (p : SignedOrder n) : BoundaryEnd n → BoundaryEnd n
  | (vertex, edge, after) => (!vertex, edge, if p.negative edge then after else !after)

/-- Follow a boundary arc at a vertex: the side after an edge meets the side before its
successor, and the side before an edge meets the side after its predecessor. -/
def aroundVertex (p : SignedOrder n) : BoundaryEnd n → BoundaryEnd n
  | (vertex, edge, after) =>
      if after then (vertex, p.rotation vertex edge, false)
      else (vertex, (p.rotation vertex).symm edge, true)

/-- The unoriented facial boundaries are equivalence classes of band-side endpoints under
joining across bands and around vertices. Counting classes counts each face once, not once
for each direction of travel. -/
def Face (p : SignedOrder n) : Type :=
  Quot fun a b : BoundaryEnd n => b = p.acrossBand a ∨ b = p.aroundVertex a

/-- Number of faces in the two-vertex signed embedding scheme. -/
noncomputable def faceCount (p : SignedOrder n) : ℕ := Nat.card p.Face

/-- Euler genus of the connected two-vertex embedding scheme when `n > 0`:
`2 - 2 + n - faceCount`, the nonnegative difference of edges and faces. -/
noncomputable def eulerGenus (p : SignedOrder n) : ℕ := n - p.faceCount

/-- **Euler-genus lower bound for signed cyclic reversal distance**. For a signed cyclic
permutation on a nonempty set of labels, the Euler genus of its two-vertex embedding scheme
is at most the minimum number of signed cyclic reversals needed to reach the positive
identity. The initial and final orders may be replaced by their flips.

Source: Fuladi, Hubard and de Mesmay, *Degenerate crossing number and signed reversal
distance*, GD 2023, LNCS 14465, 95–109; authors' version arXiv:2308.10666v3, §4.1,
“The Bafna–Pevzner inequality from Euler’s formula”. -/
theorem_wanted eulerGenus_le_reversalDistance (p : SignedOrder (n + 1)) :
    (p.eulerGenus : ℕ∞) ≤ p.reversalDistance

end SignedOrder

end WantedExt.Biology.ComputationalBiology.SignedCyclicReversal
