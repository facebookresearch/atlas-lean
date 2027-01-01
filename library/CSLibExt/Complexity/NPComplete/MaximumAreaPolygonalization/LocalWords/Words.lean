/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.LocalWords.Joins

/-!
# Contact paths in cell coordinates

The current cable and the next cable at each end determine the path
and the polygon neighbors of its endpoints. The preceding switch and
disk sectors are recovered by inverting their arm rotations.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords

/-- By `Lanes.Pose.put_shift`, placing points with pose `p` shifted by `z`
at origin `v` is placement at zero followed by addition of `v + Lanes.vector z`. -/
private theorem put_offset (p : Lanes.Pose) (z v : Z) :
    (p.shift z).put v = fun x => v + Lanes.vector z + p.put 0 x := by
  funext x
  rw [Lanes.Pose.put_shift]
  simp only [Lanes.Pose.put, zero_add, add_assoc]

private theorem trail_transport (z v : Z) (i : Fin 6) (s : Lanes.Socket) (l : List Lanes.Run) :
    Lanes.trail v i ⟨s.pose.shift z, s.mouth⟩ (l.map (pass z)) =
      (Lanes.trail 0 i s l).map (v + Lanes.vector z + ·) := by
  induction l generalizing s with
  | nil => simp only [List.map_nil, Lanes.trail, List.map_cons, put_offset]
  | cons r l ih =>
    simp only [List.map_cons, Lanes.trail, pass, Lanes.Run.via, put_offset]
    exact congrArg (_ :: _ :: ·) (ih r.output)

/-- Each track of a transported cable at origin `v` is the original track
at zero translated by `v` plus the address displacement. -/
theorem track_transport (z v : Z) (i : Fin 6) (c : Lanes.Cable) :
    (transport z c).track v i = (c.track 0 i).map (v + Lanes.vector z + ·) := by
  rw [Lanes.Cable.track, Lanes.Cable.track, List.map_append]
  refine congrArg₂ (· ++ ·) (trail_transport z v i c.fromArm c.runs) ?_
  rw [List.map_map]
  exact congrArg (fun f => (c.dst.extra i).map f) (put_offset c.stop z v)

private def prior : Lanes.Sink → Lanes.Sink
  | .pin => .pin
  | .two i => .two (i - 1)
  | .three i => .three (i - 1)
  | .double i => .double (3 - i)

private theorem prior_succ (a : Lanes.Sink) : prior a.succ = a := by
  cases a <;> simp [prior, Lanes.Sink.succ]

variable {m k : ℕ} {b : List Bool}

/-- Inverting `route_front` with `Lanes.Source.test`, the previous switch
incidence has the same start pose and the preceding source sector. -/
private theorem preceding_source (e : Line m k b) :
    let f := (diagram m k b).s.symm e
    (route f).start = (route e).start ∧ (route f).src = (route e).src.prev := by
  have h := route_front ((diagram m k b).s.symm e)
  dsimp only at h ⊢
  rw [Equiv.apply_symm_apply] at h
  rw [h.1, h.2, (Lanes.Source.test _).1]
  exact ⟨rfl, rfl⟩

/-- Inverting `route_rear` with `prior_succ`, the previous disk incidence
has the same stop pose and the preceding sink sector. -/
private theorem preceding_sink (e : Line m k b) :
    let f := (diagram m k b).t.symm e
    (route f).stop = (route e).stop ∧ (route f).dst = prior (route e).dst := by
  have h := route_rear ((diagram m k b).t.symm e)
  dsimp only at h ⊢
  rw [Equiv.apply_symm_apply] at h
  rw [h.1, h.2, prior_succ]
  exact ⟨rfl, rfl⟩

private def read (c s t : Lanes.Cable) (q : Switch.Kind) :
    Z × List Z × Z × Z × Z × Z × Z :=
  let sw := fun i => c.start.put 0 (c.src.sw i)
  let far := fun i => t.start.put 0 (t.src.sw i)
  let before := fun i => c.stop.put 0 ((prior c.dst).join i)
  let after := fun i => s.stop.put 0 (s.dst.join i)
  match q with
  | .main =>
    (sw 0, c.track 0 2 ++ c.dst.around.map (c.stop.put 0) ++ (t.track 0 3).reverse,
      far 1, sw 1, c.start.put 0 (c.src.prev.sw 3), far 2, far 0)
  | .leaf => (sw 2, c.track 0 4, before 3, sw 3, sw 1, before 0, before 2)
  | .outgoing =>
    (after 0, (s.track 0 1).reverse, sw 3, after 1, after 3, s.start.put 0 (s.src.sw 0), sw 2)
  | .incoming =>
    (before 2, (c.track 0 5).reverse ++ c.src.around.map (c.start.put 0) ++ s.track 0 0,
      after 1, before 3, before 1, after 2, after 0)

/-- Relative first vertex, interior list, last vertex, and the two polygon
neighbors at each end, indexed by flags, arm, and contact kind. -/
noncomputable def table (a : Mode) (t : Token a) :=
  let c := local_cables.choose a t
  read c.1 c.2.1 c.2.2

/-- For any cell of a masked rectangle, translating its table entry by the
cell origin at displacement `v` gives the path and the two polygon neighbors
of each endpoint for the specified arm and contact kind. -/
theorem table_spec (b : List Bool) (u : Positions.Box m k)
    (t : Token (flags b u)) (q : Switch.Kind) (v : Z) :
    let g := diagram m k b
    let p := (Lanes.Cable.bundles v (route (m := m) (k := k) (b := b))).paths g
    let i := (q, lineAt b u t)
    let w := v + Lanes.vector (offset u)
    let (x, l, y, a, c, d, e) := table (flags b u) t q
    p.first i = w + x ∧ p.mid i = l.map (w + ·) ∧ p.second (g.disk i) = w + y ∧
    p.second i = w + a ∧ p.second ((Medial.advance g).symm i) = w + c ∧
    p.first (Medial.advance g (g.disk i)) = w + d ∧ p.first (g.disk i) = w + e := by
  obtain ⟨hc, hs, ht⟩ := local_cables.choose_spec m k b u t
  obtain ⟨ha, hb⟩ := preceding_source (lineAt b u t)
  obtain ⟨hd, he⟩ := preceding_sink (lineAt b u t)
  have hr : (diagram m k b).rev (lineAt b u t) = true := rfl
  cases q <;>
    simp [table, read, Wires.Bundles.paths, Wires.Bundles.front, Wires.Bundles.rear,
      Wires.Bundles.cables, Medial.advance, Switch.Diagram.switches, Switch.Diagram.route,
      Switch.Diagram.back, Switch.Diagram.disk, Switch.Diagram.rotateDisk, hr,
      Switch.Diagram.face, Equiv.Perm.mul_def, Lanes.Cable.bundles]
  all_goals
    simp only [ha, hb, hd, he, hc, hs, ht, track_transport, Function.comp_def]
    simp only [transport, put_offset, and_self]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords
