/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingTombstones

namespace Cslib.Algorithms.Lean.OrderedLinearProbing

open LinearProbingTombstones

universe u

-- A free slot has no entry. A non-free slot holds either a key or just a deleted key's home.
abbrev MarkedTable (K : Type u) (n : ℕ) := Vector (Option (K ⊕ Fin n)) n

variable {K : Type u} {n : ℕ}

def forgetMarks (t : MarkedTable K n) : Table K n :=
  t.map fun
    | none => .free
    | some (.inl k) => .key k
    | some (.inr _) => .tombstone

variable (hash : K → ℕ) (hn : 0 < n)

def home : K ⊕ Fin n → Fin n :=
  Sum.elim (fun k => OpenAddressing.linearProbe hash n hn k 0) id

-- Unroll at s, up to but not including the next free slot, for at most one revolution.
def entries (hn : 0 < n) (t : MarkedTable K n) (s : Fin n) : List (K ⊕ Fin n) :=
  (((probeSlots Fin.val hn s).map t.get).takeWhile Option.isSome).filterMap id

variable [LinearOrder K]

-- A tombstone participates in hash order but has no key to compare on a tie.
def InOrder (s : Fin n) (x y : K ⊕ Fin n) : Prop :=
  let a := (home hash hn x - s).val
  let b := (home hash hn y - s).val
  a < b ∨ (a = b ∧ match x, y with
    | .inl k, .inl l => k ≤ l
    | _, _ => True)

-- Pairwise comparison checks tied live keys even across intervening tombstones.
def OrderedAt (t : MarkedTable K n) (s : Fin n) : Prop :=
  let r := entries hn t s
  r.Pairwise (InOrder hash hn s) ∧
    ∀ i : Fin r.length, (home hash hn (r.get i) - s).val ≤ i.val

def Ordered (t : MarkedTable K n) : Prop :=
  Valid hash hn (forgetMarks t) ∧
  (∀ s : Fin n, t.get (OpenAddressing.linearProbe Fin.val n hn s (n - 1)) = none →
    OrderedAt hash hn t s) ∧
  ((∀ j, t.get j ≠ none) → ∃ s, OrderedAt hash hn t s)

-- At probe j a later home has smaller displacement. This test needs no scan for the run start.
def earlyQuery (t : MarkedTable K n) (k : K) : Option (Fin n) :=
  let h := home hash hn (.inl k)
  let stop (j : Fin n) := match t.get j with
    | none => true
    | some e =>
      let g := home hash hn e
      decide ((j - g).val < (j - h).val) || match e with
        | .inl l => decide (g = h ∧ k ≤ l)
        | .inr _ => false
  ((probeSlots hash hn k).find? stop).bind fun j =>
    if t.get j = some (.inl k) then some j else none

-- Carry the overwritten entry one slot forward. Only the last displaced entry is discarded.
def shiftAlong (t : MarkedTable K n) (k : K) (path : List (Fin n)) : MarkedTable K n :=
  (path.foldl (fun (v, carry) j => (v.set j.val carry j.isLt, v.get j))
    (t, some (.inl k))).1

-- The scan starts at offset d of the run. The shift starts at a and ends at b, inclusive.
def Insertion (t : MarkedTable K n) (k : K) (out : MarkedTable K n) : Prop :=
  let x : K ⊕ Fin n := .inl k
  let h := home hash hn x
  (t.get h = none ∧ out = t.set h.val (some x) h.isLt) ∨
    ∃ s : Fin n,
      (t.get (OpenAddressing.linearProbe Fin.val n hn s (n - 1)) = none ∨
        ((∀ j, t.get j ≠ none) ∧ OrderedAt hash hn t s)) ∧
      let r := entries hn t s
      let d := (h - s).val
      d < r.length ∧ ∃ a b : ℕ, d ≤ a ∧ a ≤ b ∧ b ≤ r.length ∧ b < n ∧
        (∀ e ∈ (r.drop d).take (a - d), InOrder hash hn s e x) ∧
        (∀ e ∈ r.drop a, InOrder hash hn s x e) ∧
        (b = r.length ∨ ∃ g, r[b]? = some (.inr g)) ∧
        out = shiftAlong t k (((probeSlots hash hn k).drop (a - d)).take (b - a + 1))

/-- **Ordered linear probing.** For a fixed linear order on keys, a natural-valued hash
function and a capacity $n>0$, supply an insertion operation with the following guarantees.
A key's home is its hash modulo $n$. The empty table must satisfy the following invariant.
Live keys are unique and reachable by probing from home before encountering any free slot.
In each maximal non-free run starting at $s$, every entry's home $h$ has offset
$(h-s)\bmod n$ no greater than its slot offset from $s$. These home offsets are nondecreasing,
with ties between live keys broken by key order. A run starts just after a free slot; if there
are no free slots, one start must witness the order and forward placement for the whole circle.

On any table satisfying the invariant, scan from the requested key's home for at most $n$
slots. Stop at a free slot, a match, or the first later entry in the order, skipping a
tombstone on a hash tie. This must return the same matching slot or absence as ordinary
linear probing. Replacing a match by a tombstone bearing its home preserves the invariant.

Reject a live key. For a fresh key, write directly at a free home or scan forward to its
ordered position in the unrolled run. Shift by one through the next free slot or through
a tombstone at or beyond that position, consuming it. A successful insertion must preserve
the invariant. Failure on a fresh key requires both a lack of free slots and no such shift.

For every finite list of insertions from empty, ordered and ordinary linear probing must
both fail or both succeed with the same set of non-free positions.

Source: Ole Amble and Donald E. Knuth, *Ordered Hash Tables*, The Computer Journal 17(2),
1974 (not read; unverified).

Source: Michael A. Bender, Bradley C. Kuszmaul and William Kuszmaul,
*Linear Probing Revisited: Tombstones Mark the Demise of Primary Clustering*,
FOCS 2021, arXiv:2107.01250 (not read; unverified). -/
def_wanted orderedLinearProbing (hash : K → ℕ) (hn : 0 < n) :
    { put : MarkedTable K n → K → Option (MarkedTable K n) //
      Ordered hash hn (Vector.replicate n none) ∧
      (∀ t, Ordered hash hn t → ∀ k : K,
        earlyQuery hash hn t k = query hash hn (forgetMarks t) k ∧
        (∀ j, earlyQuery hash hn t k = some j →
          Ordered hash hn (t.set j.val (some (.inr (home hash hn (.inl k)))) j.isLt)) ∧
        match put t k with
        | none => k ∈ liveKeys (forgetMarks t) ∨
            ((∀ j, t.get j ≠ none) ∧ ¬ ∃ out, Insertion hash hn t k out)
        | some out => k ∉ liveKeys (forgetMarks t) ∧ Insertion hash hn t k out ∧
            Ordered hash hn out) ∧
      ∀ keys : List K,
        (keys.foldlM put (Vector.replicate n none)).map (fun t j => t.get j ≠ none) =
        (keys.foldlM (insert hash hn) (empty K n)).map (fun t j => t.get j ≠ .free) }

end Cslib.Algorithms.Lean.OrderedLinearProbing
