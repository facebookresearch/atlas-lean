/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cable
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Edges
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Corners

/-!
# Edges and corner directions of the assembled wires
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Switch Wires

variable {E : Type} [Fintype E] {g : Diagram E} {c : E → Cable}

/-- In a finite weave at any translation, after a cut between two
internal vertices of a subdivided wiring, every undirected adjacency
is a segment of a placed template, in one direction or the other. -/
theorem Weave.edges (h : Weave g c) (v : Z) :
    let p := (Cable.bundles v c).paths g
    ∀ (u : p.Vertex) (hu : p.OpenAt u), u.2.val < (p.mid u.1).length →
      ∀ x y, (p.wiring u hu).Adj (Medial.advance g) x y →
        Ink (chart c) v (p.atVertex x) (p.atVertex y) := by
  intro p u hu _ x y hxy
  rcases hxy with ⟨_, he⟩ | ⟨_, he⟩
  · exact h.directed_ink v u hu x y he
  · exact (h.directed_ink v u hu y x he).symm

/-- In a finite weave at any translation with a cut between two
internal vertices of a subdivided wiring, the second and third
neighbors at any three-neighbor vertex form a positive angle. Its
first neighbor lies strictly outside that angle and itself has at
most two neighbors. -/
theorem Weave.corners (h : Weave g c) (v : Z) :
    let p := (Cable.bundles v c).paths g
    ∀ u : p.Vertex, p.OpenAt u → u.2.val < (p.mid u.1).length →
      ∀ x y z w, p.incident (Medial.advance g) u x = [y, z, w] →
        outward (p.atVertex x) (p.atVertex z) (p.atVertex w) (p.atVertex y) ∧
          (p.incident (Medial.advance g) u y).length ≤ 2 := by
  exact fun u _ _ => h.incident_three v u

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
