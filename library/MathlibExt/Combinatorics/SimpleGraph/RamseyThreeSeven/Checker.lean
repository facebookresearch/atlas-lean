/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Combinatorics.Colex

/-!
The finite checks use lower triangular adjacency masks; bit `j` of row `i` records the pair
when `j < i`.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

@[expose] public section

/-- Encode a Boolean predicate on a list as a bitmask in list order. -/
def bits {α : Type*} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => 2 * bits p xs + (p x).toNat

/-- Enumerate independent `k`-sets among the first `n` labels outside the forbidden mask. -/
def indeps (rows : Array Nat) : Nat → Nat → Nat → List Nat
  | _, _, 0 => [0]
  | 0, _, _ + 1 => []
  | n + 1, ban, k + 1 =>
    indeps rows n ban (k + 1) ++ (if ban.testBit n then [] else
      (indeps rows n (ban ||| rows[n]?.getD 0) k).map (fun s => s ||| 2^n))

/-- Test whether there are no `k` pairwise disjoint masks; equal masks may be chosen twice. -/
def cliqueFree : Nat → List Nat → Bool
  | 0, _ => false
  | k + 1, xs => xs.all fun a => cliqueFree k (xs.filter fun b => a ≤ b && (a &&& b == 0))

/-- A `true` result rules out six pairwise compatible independent five-sets, allowing repetition.
Two choices are compatible if their union meets every independent five-set in the core. -/
def checkCore (rows : Array Nat) : Bool :=
  let sets := indeps rows rows.size 0 5
  let masks := sets.map fun a => bits (fun b => a &&& b == 0) sets
  cliqueFree 6 masks

/-- Encode a finite set of natural labels by its binary expansion. -/
abbrev enc (s : Finset Nat) : Nat := Finset.equivBitIndices.symm s

/-- Append independent neighborhood rows, in reverse list order, to the labeled core. -/
def stack : Array ℕ → List ℕ → Array ℕ
  | r, [] => r
  | r, x :: xs => (stack r xs).push x

/-- Join a root to the new independent rows and to none of the original core vertices. -/
def glue (r : Array Nat) (rs : List Nat) : Array Nat :=
  (stack r rs).push (enc (range (r.size + rs.length) \ range r.size))

/-- An independent set of the core, recorded by cardinality and bitmask. -/
abbrev Test := Nat × Nat

/-- Enumerate the independent sets of cardinality strictly below the independence bound. -/
def tests (r : Array Nat) (k : Nat) : List Test :=
  (List.range k).flatMap fun j => (indeps r r.size 0 j).map (j, ·)

/-- Whether a neighborhood row misses every member of an independent set. -/
def missed (s a : Nat) := a &&& s == 0

/-- Mark the independent sets whose remaining capacity is at most `j`. -/
def slackMask (ts : List Test) (k : Nat) (taken : List Nat) (j : Nat) :=
  bits (fun t => decide (k ≤ t.1 + taken.countP (missed t.2) + j)) ts

/-- Mark the independent sets missed by a given neighborhood row. -/
def misses (ts : List Test) (a : Nat) := bits (fun t => missed t.2 a) ts

/-- Update the capacity masks when one more row is chosen. -/
def extendSlack (cap : Nat → Nat) (d : Nat) (j : Nat) := cap j ||| (cap (j+1) &&& d)

/-- One possible neighborhood row: the vertex mask, its size, and its disjointness profile. -/
structure OptionRow where
  code : Nat
  size : Nat
  miss : Nat
  deriving DecidableEq

/-- Precompute disjointness profiles for independent rows meeting the minimum size. -/
def options (ts : List Test) (lo : Nat) :=
  (ts.filter (fun t => decide (lo ≤ t.1))).map (fun t => OptionRow.mk t.2 t.1 (misses ts t.2))

/-- Row choices that can still occur in a completion of length `d + 1`. -/
def live (opts : List OptionRow) (lo d lb room : Nat) (cap : Nat → Nat) :=
  opts.filter fun a => decide (lb ≤ a.code ∧ a.size + d * lo ≤ room ∧ cap 0 &&& a.miss = 0)

/-- Test all extensions in row order. A row discarded at one depth stays discarded below it. -/
def visit (post : List Nat → Bool) (lo : Nat) :
    Nat → List OptionRow → Nat → Nat → List Nat → (Nat → Nat) → Bool
  | 0, _, _, _, taken, _ => post taken
  | d + 1, opts, lb, room, taken, cap =>
    let keep := live opts lo d lb room cap
    keep.all fun a => visit post lo d keep a.code (room - a.size) (a.code :: taken)
      (extendSlack cap a.miss)

/-- Test all extensions of a labeled core by an independent neighborhood of size `d`. -/
def check (r : Array Nat) (k d lo room : Nat) (post : List Nat → Bool) :=
  let ts := tests r k
  visit post lo d (options ts lo) 0 room [] (slackMask ts k [])

/-- All lower triangular adjacency matrices on `n` labeled vertices. -/
def codes : Nat → List (Array Nat)
  | 0 => [#[]]
  | n + 1 => (codes n).flatMap (fun r => (List.range (2^n)).map (r.push ·))

/-- Complement all adjacency bits below the diagonal; the other bits are ignored. -/
def compRows (r : Array Nat) := r.map (fun a => (2^r.size-1) ^^^ a)

/-- Test absence of both an independent `(k + 1)`-set and a triangle. -/
def possible (r : Array Nat) (k : Nat) :=
  (indeps r r.size 0 (k + 1)).isEmpty && (indeps (compRows r) r.size 0 3).isEmpty

/-- Look up an unordered pair in the lower triangle of a row matrix. -/
def link (r : Array Nat) (i j : Nat) := (r[max i j]?.getD 0).testBit (min i j)

/-- Look up a relabeling, extending it by the identity beyond its array. -/
def rename (p : Array Nat) (i : Nat) := p[i]?.getD i

/-- Check that a proposed relabeling preserves every unordered pair of distinct vertices. -/
def IsoOK (r t p : Array Nat) := r.size == t.size && p.size == r.size &&
  (List.range r.size).all fun i =>
    decide (rename p i < r.size) && (List.range i).all fun j =>
      rename p i != rename p j && link r i j == link t (rename p i) (rename p j)

/-- Check for a relabeling between two small adjacency matrices. -/
def isomorphic (r s : Array Nat) : Bool :=
  (List.range r.size).reverse.permutations'.any fun p => IsoOK r s p.toArray

/-- Check that a catalogue represents every labeled graph satisfying the two clique bounds. -/
def boundedCensus (n k : Nat) (cs : List (Array Nat)) :=
  (codes n).all fun r => !possible r k || cs.any (isomorphic r)

/-- One leaf of the extension search, its representative index and its relabeling. -/
structure Entry where
  keys : List Nat
  tgt : Nat
  perm : Array Nat

/-- Check that the chosen rows give a graph isomorphic to the indicated representative. -/
def covered (r : Array Nat) (cs : List (Array Nat)) (es : List Entry) (ks : List Nat) :=
  es.any fun e => e.keys == ks && (cs[e.tgt]?).any (fun s => IsoOK (glue r ks) s e.perm)

/-- Count the ordered adjacent pairs of distinct labels. -/
def arcs (r : Array Nat) := (((range r.size) ×ˢ (range r.size)).filter fun e =>
  decide (e.1 ≠ e.2) && link r e.1 e.2).card


end

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
