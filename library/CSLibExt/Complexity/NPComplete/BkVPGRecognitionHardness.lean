/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionDefs
import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Reduction

/-!
# SAT reduces to RECOGNITION OF B_k-VPG graphs

SAT reduces to GRID INTERSECTION GRAPH RECOGNITION. For `k = 0`, each edge of the bipartite graph
gets an induced four-cycle of its own; in a model by straight paths it makes the two segments of the
edge cross.

For `k ≥ 1`, each vertex on an edge of that new graph is replaced by a *pin*. A pin has a wall for
every vertex, every edge and every incidence of a grid of `(k + 5) × (2 k + 10)` cells, and two
*hosts*, each with a *partner*. Inside the pin, a host is adjacent only to its partner and to the
walls that it uses as doors along a staircase of cells, which leads it through `k + 1` *rooms* and
out of the grid; the partner has doors on the other two sides of the same rooms. Both hosts of a
vertex are joined to both hosts of each of its neighbours.

* **Soundness.** Take a model by paths with at most `k` bends. A host and its partner meet in every
  room, by a discrete form of Hex, and in the same order. Between two such meetings the host passes
  a door that the partner misses, so the two pieces differ, and this costs two bends. The `2 k`
  bends at hand are then used up, and the host leaves the grid along a straight *tip*. A neighbour's
  host avoids all walls of the pin and meets both of its hosts, whose cells are different; so it
  runs outside all cells and meets them on their tips. The tips of the first hosts, with a far
  point for each vertex on no edge, form a model without bends.
* **Completeness.** Draw every pin next to one end of the segment of its vertex, small enough to
  meet nothing else, and let the tips of its hosts follow the segment side by side.

## Map

All files below are in `BkVPGRecognitionHardness`; main lemmas are in parentheses.

* `Straight`, `Double`, `Transform`: grid paths and segments, and models scaled by two.
* `Sausage`: two grid paths with at most `k` bends each, meeting at `k + 1` points in order with
  distinct subpaths between each consecutive pair, are straight after the last meeting. This is used
  when, between consecutive meetings, the first path has a point that the second misses
  (`straight_of_meetings`).
* `Wind`, `Jordan`, `Hex`, `Between`, `HexIdx`: winding numbers of closed grid walks, a discrete
  Jordan theorem (`jordan`), and Hex inside and outside a simple closed walk (`hex4`, `hex4_out`).
* `Arcs`, `Mesh`, `MeshKappa`, `Face`, `FaceHex`, `FaceSys`: drawings of walls and the simple closed
  walk around each face (`face_simpleLoop`).
* `Sides`, `Parity`, `Around`, `Chain`, `FaceSides`: every face has a side, these are pairwise
  disjoint (`cell_disj`), and a door joins the sides of its two faces (`door_cells`).
* `Walk`, `NoodleWalk`, `Pair`, `Pin`, `Seal`: the way of a host through its doors (`host_walk`),
  its meetings with its partner (`ascent_meet`), its tip (`pin`), and paths outside all cells
  (`seal_top`).
* `Grid`, `Stair`, `PinSound`: the grid, the staircases and the tips of a pin (`pin_sound`).
* `Pins`, `PinsWF`, `Sound`: the new graph and soundness (`bk_to_b0`).
* `PinDraw`, `PinModel`, `Placement`, `Frames`: the drawing of a pin (`local_meet`), its place
  (`placement`), and completeness (`pins_complete`).
* `ZeroBends`, `Reduction`: the case `k = 0`, polynomial time and the reduction
  (`satDec_polyManyOneRed_bk`).

## Credit

Source:
S. Chaplick, V. Jelínek, J. Kratochvíl and T. Vyskočil, "Bend-bounded path intersection graphs:
sausages, noodles, and waffles on a grill", WG 2012, Lecture Notes in Computer Science 7551
(2012), 274-285, doi:10.1007/978-3-642-34611-8_28 (Theorem 3 of arXiv:1206.5159v1, the version read
here).

Pins, their tips, and two parallel hosts in place of each vertex are ideas of that paper. Its proof
controls the drawing by a forcing lemma, whose idea its authors credit to J. Kratochvíl and
J. Matoušek, "Intersection graphs of segments", Journal of Combinatorial Theory, Series B 62 (1994),
289-315 (not read; unverified). Here winding numbers around the faces of a grid take the place of
that lemma. This formalization makes no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/-- **SAT reduces to RECOGNITION OF B_k-VPG graphs for every fixed `k`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Chaplick, Jelínek, Kratochvíl and Vyskočil (2012). -/
public theorem satDec_polyManyOneRed_bkVPGRecognition (k : ℕ) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (bkVPGRecognitionDec k) :=
  Internal.satDec_polyManyOneRed_bk k

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
