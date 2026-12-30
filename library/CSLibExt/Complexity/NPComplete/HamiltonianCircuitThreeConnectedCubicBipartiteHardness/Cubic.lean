/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Selectors
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Replacement
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

/-!
# The cubic graph and its labels

Pair an outgoing selector with the color reverse of an incoming one. The bridge
vertices are joined. Both end caps connect back to the opposite bridge by spare edges,
closing a ring around the rails. Opposite hexagons receive two links: a spare link
and a possible arc. Each white vertex is replaced by a fragment with three terminals.
The two-copy fragment prevents a spare link or absent arc from entering a tour. At
other white vertices a cycle with antipodal chords, minus one vertex, allows any pair.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector

/-- Side (`false` for outgoing), directed vertex, and position on its selector. -/
abbrev Site := Bool × ℕ × ℕ

/-- Positions in the `2k` selectors of a graph on `k` directed vertices. -/
def belongs (k : ℕ) (x : Site) : Prop := x.2.1 < k ∧ x.2.2 < width k

/-- Local colors are reversed in the incoming selector. -/
def white (x : Site) : Bool := light x.2.2 != x.1

/-- For opposite sides, test the directed arc from the outgoing site's vertex to
the incoming site's vertex. The positions are checked separately in `active`. -/
def allowed (arc : ℕ → ℕ → Bool) (x y : Site) : Bool :=
  if x.1 then arc y.2.1 x.2.1 else arc x.2.1 y.2.1

/-- Before replacing white sites, keep selector edges, bridges and links for present arcs.
The site bounds are imposed separately by `belongs`. -/
def active (k : ℕ) (arc : ℕ → ℕ → Bool) (x y : Site) : Prop :=
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ near k x.2.2 y.2.2) ∨
  (x.1 ≠ y.1 ∧ ((x.2.1 = y.2.1 ∧ x.2.2 = 0 ∧ y.2.2 = 0) ∨
    (x.2.2 = leaf y.2.1 ∧ y.2.2 = leaf x.2.1 ∧ allowed arc x y = true)))

/-- All edges of the scaffold, including the extra edges for connectivity. -/
def scaffold (k : ℕ) (x y : Site) : Prop :=
  active k (fun _ _ => true) x y ∨ (x.1 ≠ y.1 ∧
    ((x.2.1 = y.2.1 ∧ ((x.2.2 = 0 ∧ y.2.2 = 2) ∨ (x.2.2 = 2 ∧ y.2.2 = 0))) ∨
      (x.2.2 = 6 * y.2.1 + 6 ∧ y.2.2 = 6 * x.2.1 + 6)))

/-- Whether a vertex has a spare edge, including a contact for an absent arc. -/
def locked (arc : ℕ → ℕ → Bool) (x : Site) : Bool :=
  let p := x.2.2
  let j := (p - 7) / 6
  decide (p = 2 ∨ p % 6 = 0 ∨ (7 ≤ p ∧ p % 6 = 1 ∧
    (if x.1 then arc j x.2.1 else arc x.2.1 j) = false))

/-- Index the three contacts of a vertex. At a hexagon vertex the two cycle edges
come first. Index 2 is reserved for the spare link whenever there is one. -/
def slot (x y : Site) : ℕ :=
  let p := x.2.2
  let q := y.2.2
  if p = 0 then (if q = 1 then 0 else if q = 0 then 1 else 2)
  else if p = 1 then (if q = 0 then 0 else if q = 3 then 1 else 2)
  else if p = 2 then (if q = 0 then 2 else if q % 6 = 4 then 0 else 1)
  else if x.1 ≠ y.1 then 2
  else if (if p % 6 = 3 then q = p + 5 else q + 1 = p) then 0
  else if (if p % 6 = 2 then q + 5 = p else q = p + 1) then 1
  else 2

/-- Labels at the three sockets of a fragment, according to whether it forbids socket 2. -/
def terminal (ban : Bool) (i : ℕ) : ℕ :=
  if i = 0 then (if ban then 33 else 2) else if i = 1 then 66 else if ban then 9 else 34

/-- Internal edges, on labels 2 through 66, for each of the two fragments. -/
def internal (ban : Bool) (u v : ℕ) : Prop :=
  if ban then Fragment.DoubleStep u v else
    u + 1 = v ∨ v + 1 = u ∨ u + 33 = v ∨ v + 33 = u

/-- At each directed vertex and each position, the two selectors supply one site
of each color. A black site gets offset 0 and the white fragment gets offsets 1 to 65. -/
def site (k x : ℕ) : Site :=
  let p := x / 66 % width k
  (light p != (x % 66 != 0), x / 66 / width k, p)

/-- A template edge within a white site or a link from a black vertex to a white terminal.
The output filter imposes bounds and accepts either order. -/
def joined (k : ℕ) (arc : ℕ → ℕ → Bool) (x y : ℕ) : Prop :=
  let u := site k x
  let v := site k y
  let i := x % 66
  let j := y % 66
  (i ≠ 0 ∧ j ≠ 0 ∧ u = v ∧ internal (locked arc u) (i + 1) (j + 1)) ∨
  (i = 0 ∧ j ≠ 0 ∧ scaffold k u v ∧ j + 1 = terminal (locked arc v) (slot v u))

open Classical in
/-- List every edge once, in increasing endpoint order. -/
noncomputable def render (k : ℕ) (arc : ℕ → ℕ → Bool) :
    HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance :=
  let n := k * width k * 66
  (n, ((List.range n) ×ˢ (List.range n)).filter fun e =>
    decide (e.1 < e.2 ∧ (joined k arc e.1 e.2 ∨ joined k arc e.2 e.1)))

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
