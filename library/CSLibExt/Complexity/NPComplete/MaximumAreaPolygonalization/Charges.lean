/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Gaps
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interior

/-!
# Incidence and coordinate hypotheses for charging a drawing

An index names a site, with the root at the origin. Each neighbor
contributes one port to the site. The neighbors are distinct from
each other and from the site. These conditions do not require any
particular order of the sites in the input word beyond the first one.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

/-- Neighbor positions in the order of the ports. -/
def neighbors (s : Site) : List Z :=
  s.wire :: match s.other with
    | .terminal => []
    | .bend a => [a]
    | .corner a c => [a, c]

/-- The ordinary points in the encoded instance, excluding the two
distant vertices and both endpoints of the base. -/
def ordinary (d : Drawing) : List (ℝ × ℝ) :=
  (d.rest.flatMap (points d.bound)).map Tiles.pt

/-- A finite enumeration of sites with distinct positions. The root
is a terminal at the origin. All other sites lie strictly between the
two right diagonal rays from the origin. The coordinate bounds leave
room for the row stride of the index. The adjacency relation lists
exactly the indicated neighbors in both directions. -/
structure Board {ι : Type} (d : Drawing) (s : ι → Site) (adj : ι → ι → Prop) (r : ι) :
    Prop where
  large : 1000 ≤ d.bound
  count : d.rest.length + 1 ≤ d.bound ^ 3
  enumeration : ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧ l.map s = d.start :: d.rest
  start : s r = d.start
  origin : d.start.pos = (0, 0)
  terminal : d.start.other = .terminal
  different : Function.Injective (fun i => (s i).pos)
  bounded : ∀ i, Box ((d.bound : ℤ) / 2) (s i).pos
  cone : ∀ i, i ≠ r → |(s i).pos.2| < (s i).pos.1
  distinct : ∀ i, ((s i).pos :: neighbors (s i)).Nodup
  listed : ∀ i, ∀ y ∈ neighbors (s i), ∃ j, (s j).pos = y
  edges : ∀ i j, adj i j ↔ (s j).pos ∈ neighbors (s i)
  symmetric : ∀ i j, adj i j → adj j i

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
