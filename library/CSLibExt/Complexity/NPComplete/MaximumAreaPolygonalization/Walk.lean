/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Routing

/-!
# Sites along an opened path

A wire description gives both endpoints, its interior word and the
two polygon neighbors at each endpoint. The local coordinate table
reads this data in order. At the designated cut the second interior
point is moved to the origin. The third interior point marks the wire
to the origin by repeating its own position.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

open Layout Equiv

/-- An endpoint, interior word, endpoint and four adjacent corners. -/
abbrev Tape := Z × List Z × Z × Z × Z × Z × Z

namespace Tape

/-- Translate the interior and all six distinguished points. -/
def move (w : Z) : Tape → Tape
  | (x, l, y, a, c, d, e) =>
    (w + x, l.map (w + ·), w + y, w + a, w + c, w + d, w + e)

/-- The number of internal vertices. -/
def size (t : Tape) := t.2.1.length

/-- Read one vertex, returning the initial vertex for out-of-range indices. -/
def point (t : Tape) (j : ℕ) := (t.1 :: (t.2.1 ++ [t.2.2.1])).getD j t.1

/-- Raw neighbor coordinates before moving a terminal to the origin. -/
def near (t : Tape) (cut : Bool) (j : ℕ) :=
  let (_, _, _, a, c, d, e) := t
  let prev := t.point (j - 1)
  let next := t.point (min (j + 1) (t.size + 1))
  if j = 0 then [next, a, c]
  else if j = t.size + 1 then [prev, d, e]
  else if cut ∧ j = 1 then [prev]
  else if cut ∧ j = 2 then [next]
  else [next, prev]

/-- Translation preserves the number of internal vertices. -/
theorem move_size (w : Z) (t : Tape) : (move w t).size = t.size := by
  simp [move, size]

/-- Translation acts pointwise on a wire. -/
theorem move_point (w : Z) (t : Tape) (j : ℕ) : (move w t).point j = w + t.point j := by
  simpa [move, point] using
    (List.getD_map (l := t.1 :: (t.2.1 ++ [t.2.2.1])) (n := j) (d := t.1) (w + ·))

/-- Translation preserves the choice of neighbors, including at a cut. -/
theorem move_near (w : Z) (t : Tape) (cut : Bool) (j : ℕ) :
    (move w t).near cut j = (t.near cut j).map (w + ·) := by
  simp only [near, move_size, move_point]
  split_ifs <;> rfl

end Tape

/-- At a bend the predecessor takes the wire slot. At a corner the
two polygon neighbors follow the compulsory neighbor in the list. -/
def record (z : Z) : List Z → Site
  | [a, b, c] => ⟨z, a, .corner b c⟩
  | [a, b] => ⟨z, b, .bend a⟩
  | [a] => ⟨z, a, .terminal⟩
  | _ => ⟨z, z, .terminal⟩

/-- Site position is the argument supplied to the record. -/
theorem record_pos (z : Z) (l : List Z) : (record z l).pos = z := by
  unfold record
  split <;> rfl

/-- An entry for the tile table. The second interior vertex of the
cut path is supplied separately as the external root. -/
def row (cut : Bool) (j : ℕ) (z : Z) (l : List Z) : List Site :=
  if cut ∧ j = 2 then [] else
    let s := record z l
    [if cut ∧ j = 3 then {s with wire := z} else s]

/-- All entries for a single wire. -/
def rows (cut : Bool) (t : Tape) :=
  (List.finRange (t.size + 2)).flatMap fun j : Fin (t.size + 2) =>
    row cut j.val (t.point j) (t.near cut j)

namespace Paths

variable {X : Type} {τ : Perm X} (p : Paths τ) (σ : Perm X)

/-- Coordinates and adjacent corners read from a family of paths. -/
def tape (i : X) : Tape :=
  (p.first i, p.mid i, p.second (τ i), p.second i, p.second (σ.symm i),
    p.first (σ (τ i)), p.first (τ i))

/-- Reading any vertex on a path recovers its coordinate. -/
theorem tape_point (x : p.Vertex) : (p.tape σ x.1).point x.2 = p.atVertex x := by
  exact List.getD_eq_getElem (l := p.word x.1) (d := p.first x.1) (n := x.2.val)
    (by simp [word, Nat.add_assoc])

variable {p} {v : p.Vertex}

/-- All paths have internal vertices. On the path with the cut,
the cut follows index one and the first three positive indices
are internal. -/
structure Opening (v : p.Vertex) : Prop extends p.OpenAt v where
  index : v.2.val = 1
  room : 3 ≤ (p.mid v.1).length

variable {σ}

/-- Equality of wire and index identifies a vertex. -/
theorem vertex_eq {x y : p.Vertex} :
    x = y ↔ x.1 = y.1 ∧ x.2.val = y.2.val := by
  exact Sigma.mk.inj_iff.trans (and_congr_right fun h => Fin.heq_ext_iff (by rw [h]))

private theorem at_last (p : Paths τ) (i : X) : p.atVertex (p.last i) = p.second i := by
  rw [last, stop_coord, apply_symm_apply]

/-- At a valid opening, the tape with the correct cut flag gives
the coordinates of the incidence list in order. -/
theorem tape_near (h : Opening v) (σ : Perm X) (x : p.Vertex) (cut : Bool)
    (hc : cut ↔ x.1 = v.1) :
    (p.tape σ x.1).near cut x.2 = (p.incident σ v x).map p.atVertex := by
  classical
  have ha : (p.tape σ x.1).point (min (x.2.val + 1) ((p.mid x.1).length + 1)) =
      p.atVertex (p.advance x) := p.tape_point σ (p.advance x)
  have hb : (p.tape σ x.1).point (x.2.val - 1) =
      p.atVertex (p.retreat x) := p.tape_point σ (p.retreat x)
  have hv : p.retreat x = v ↔ x.1 = v.1 ∧ x.2.val = 2 := by
    rw [vertex_eq, h.index]
    simp only [retreat]
    exact and_congr_right fun _ => by omega
  have hl : (p.tape σ x.1).size = (p.mid x.1).length := rfl
  have hi : x = v ↔ x.1 = v.1 ∧ x.2.val = 1 := by rw [vertex_eq, h.index]
  simp only [Tape.near, hl, ha, hb, hc, incident, hv, hi]
  split_ifs <;> simp only [List.map_cons, List.map_nil, at_last, start_coord] <;> rfl

/-- Third interior vertex when the first two are the cut terminals. -/
def exit (v : p.Vertex) := p.advance (p.advance v)

namespace Opening

variable (h : Opening v)
include h

/-- Under `Opening v`, the wire still has another interior vertex after the cut. -/
theorem internal : v.2.val < (p.mid v.1).length := by
  rw [h.index]
  exact lt_of_lt_of_le (by decide) h.room

/-- Under `Opening v`, the terminal that moves to the origin has index two. -/
theorem root_index : (p.advance v).2.val = 2 := by
  simp only [advance, h.index]
  have := h.room
  omega

/-- Under `Opening v`, the attachment has index three. -/
theorem exit_index : (exit v).2.val = 3 := by
  have hh := h.room
  simp only [exit, advance, h.index]
  omega

/-- Under `Opening v`, the two ends of the cut are distinct. -/
theorem ne_root : v ≠ p.advance v := by
  simp [vertex_eq, h.index, h.root_index]

/-- Under `Opening v`, the attachment is distinct from the moving terminal. -/
theorem exit_ne : exit v ≠ p.advance v := by
  simp [vertex_eq, h.exit_index, h.root_index]

/-- Under `Opening v`, the original cut site has just the predecessor as neighbor. -/
theorem cut_incident (σ : Perm X) : p.incident σ v v = [p.retreat v] := by
  simp [incident, h.index, h.subdivided]

/-- Under `Opening v`, the moving terminal has just the attachment as neighbor. -/
theorem root_incident (σ : Perm X) : p.incident σ v (p.advance v) = [exit v] := by
  have hh := h.room
  have hl : (p.advance v).1 = v.1 := rfl
  have he : p.retreat (p.advance v) = v :=
    vertex_eq.mpr ⟨rfl, by simp [retreat, h.root_index, h.index]⟩
  simp [incident, h.root_index, hl, he, h.ne_root.symm, exit,
    show 2 ≠ (p.mid v.1).length + 1 by omega]

/-- Under `Opening v`, the attachment has its successor and then the moving terminal. -/
theorem exit_incident (σ : Perm X) :
    p.incident σ v (exit v) = [p.advance (exit v), p.advance v] := by
  have hh := h.room
  have hl : (exit v).1 = v.1 := rfl
  have hn : exit v ≠ v := by simp [vertex_eq, h.exit_index, h.index]
  have he : p.retreat (exit v) = p.advance v :=
    vertex_eq.mpr ⟨rfl, by simp [retreat, h.exit_index, h.root_index]⟩
  simp [incident, h.exit_index, hl, he, hn, h.ne_root.symm,
    show 3 ≠ (p.mid v.1).length + 1 by omega]

/-- Under `Opening v`, a vertex lists the moving terminal exactly when it is the attachment. -/
theorem root_mem (σ : Perm X) (x : p.Vertex) :
    p.advance v ∈ p.incident σ v x ↔ x = exit v := by
  have hs : p.advance v ∈ p.incident σ v x ↔ x ∈ p.incident σ v (p.advance v) := by
    rw [incident_iff h.toOpenAt h.internal, incident_iff h.toOpenAt h.internal]
    exact or_comm
  rw [hs, h.root_incident, List.mem_singleton]

end Opening

/-- Set the coordinate of the successor of `v` to the origin. -/
def coord (v x : p.Vertex) : Z := by
  classical
  exact if x = p.advance v then (0, 0) else p.atVertex x

/-- Assign coordinates and ordered ports to each vertex. -/
def site (σ : Perm X) (v x : p.Vertex) : Site :=
  record (coord v x) ((p.incident σ v x).map (coord v))

/-- A vertex position after extending the terminal. -/
theorem site_pos (σ : Perm X) (v x : p.Vertex) : (site σ v x).pos = coord v x :=
  record_pos ..

/-- A bend exchanges the two wire neighbors, preserving the list
of neighbors up to permutation. -/
theorem site_neighbors (σ : Perm X) (v x : p.Vertex) :
    (neighbors (site σ v x)).Perm ((p.incident σ v x).map (coord v)) := by
  unfold site incident
  split_ifs <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ []

end Paths

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires
