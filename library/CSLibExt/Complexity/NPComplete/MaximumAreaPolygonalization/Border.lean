/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Corners
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.SiteTable

/-!
# Opening the first west pin

The extra vertices of track five are traversed in reverse order on
the incoming wire. Cut between them and move the second one to the
origin, keeping the joint at the edge of the square as its neighbor.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Lanes Wires Switch Schedule

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- For positive dimensions, the west pin at the start of the first row. -/
def firstPin (m k : ℕ) [NeZero m] [NeZero k] : Occ m k :=
  ⟨((0, 0), .west true), Or.inr rfl⟩

/-- For positive dimensions, the incoming wire at the first west pin. -/
def firstWire (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) : Contact (Line m k b) :=
  (.incoming, spoke b (firstPin m k))

/-- The cut flag as read by a single cell. -/
def breakAt (a : Mode) (t : Token a) (q : Kind) : Bool :=
  a.west && a.north && decide (q = .incoming) && match t with
    | .inr ⟨.west true, _⟩ => true
    | _ => false

/-- For positive dimensions, the local flag marks exactly the incoming wire of the first pin. -/
theorem break_iff (b : List Bool) (u : Positions.Box m k) (t : Token (flags b u)) (q : Kind) :
    breakAt (flags b u) t q ↔ (q, lineAt b u t) = firstWire m k b := by
  rcases u with ⟨i, j⟩
  rcases t with ⟨x, r⟩ | ⟨l, h⟩
  · simp [breakAt, firstWire, lineAt, cardinal, spoke]
    split_ifs <;> simp
  · have eq (z : Occ m k) : spoke b z = spoke b (firstPin m k) ↔ z.val = (firstPin m k).val := by
      simp [spoke, Subtype.ext_iff]
    rw [firstWire, Prod.mk.injEq, lineAt, eq]
    simp only [firstPin, Prod.mk.injEq]
    have hi : i = 0 ↔ i.val = 0 := Fin.ext_iff
    have hj : j = 0 ↔ j.val = 0 := Fin.ext_iff
    rw [hi, hj]
    rcases l with l | (_ | _) | t | t | t <;>
      simp [breakAt, flags, mode]
    tauto

/-- The paths of the translated cables with no vertex moved yet. -/
def paths (m k : ℕ) (b : List Bool) (v : Z) :=
  (Cable.bundles v (network m k b)).paths (diagram m k b)

private theorem pin_pose (b : List Bool) :
    let a := network m k b (spoke b (firstPin m k))
    a.stop = ⟨(85, 0), .south⟩ ∧ a.dst = .pin := by
  unfold network
  rw [spoke_link]
  exact ⟨rfl, rfl⟩

private theorem pin_track (b : List Bool) (x : ℤ) :
    let a := network m k b (spoke b (firstPin m k))
    ∃ l, (a.track (x, 1702500) 5).reverse =
      (x - 1000, 1000) :: (x - 1000, 0) :: (x + 10000, 0) :: l := by
  intro a
  let e := spoke b (firstPin m k)
  have ha := pin_pose (m := m) (k := k) b
  change a.stop = _ ∧ a.dst = _ at ha
  have hm (r : Run) (h : r ∈ a.runs) : r.stamp ∈ chart (network m k b) :=
    mem_chart _ e (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  obtain ⟨_, w, hw⟩ := ((weave m k b).fit e).chain hm (x, 1702500) 5
  change trail _ _ a.fromArm a.runs = w ++ [a.toArm.pose.put _ (a.toArm.mouth.take 5)] at hw
  refine ⟨w.reverse, ?_⟩
  rw [Cable.track, hw, Cable.toArm, ha.1, ha.2]
  simp [Sink.extra, Sink.mouth, Mouth.take, pitch, Pose.put, vector, Tiles.rot, Prod.ext_iff]
  omega

private theorem pin_mid (b : List Bool) (x : ℤ) :
    ∃ l, (paths m k b (x, 1702500)).mid (firstWire m k b) =
      (x - 1000, 1000) :: (x - 1000, 0) :: (x + 10000, 0) :: l := by
  obtain ⟨l, hl⟩ := pin_track (m := m) (k := k) b x
  unfold paths firstWire
  simp only [Bundles.paths, Bundles.cables, Cable.bundles, hl, List.cons_append]
  exact ⟨_, rfl⟩

private theorem room (b : List Bool) (x : ℤ) :
    3 ≤ ((paths m k b (x, 1702500)).mid (firstWire m k b)).length := by
  obtain ⟨_, h⟩ := pin_mid (m := m) (k := k) b x
  rw [h]
  simp

/-- For positive dimensions, cut after the first interior vertex on the first wire. -/
def cut (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) (x : ℤ) :
    (paths m k b (x, 1702500)).Vertex :=
  ⟨firstWire m k b, ⟨1, by have := room (m := m) (k := k) b x; omega⟩⟩

/-- For positive dimensions, the cut on the first wire satisfies `Paths.Opening`. -/
theorem opening (b : List Bool) (x : ℤ) : Paths.Opening (cut m k b x) where
  subdivided := Bundles.subdivided _ _ (fun e i => Cable.nonempty _ _ i)
  left := Nat.zero_lt_succ _
  right := by
    change 1 < ((paths m k b (x, 1702500)).mid (firstWire m k b)).length + 1
    have := room (m := m) (k := k) b x
    omega
  index := rfl
  room := room b x

/-- For positive dimensions and translation `(x, 1702500)`, the moving terminal and attachment
have raw coordinates `(x - 1000, 0)` and `(x + 10000, 0)`, respectively. -/
theorem lead (b : List Bool) (x : ℤ) :
    let p := paths m k b (x, 1702500)
    let v := cut m k b x
    p.atVertex (p.advance v) = (x - 1000, 0) ∧
      p.atVertex (Paths.exit v) = (x + 10000, 0) := by
  let p := paths m k b (x, 1702500)
  let v := cut m k b x
  have h := opening (m := m) (k := k) b x
  obtain ⟨l, hl⟩ := pin_mid (m := m) (k := k) b x
  have pt (y : p.Vertex) (hy : y.1 = firstWire m k b) :
      p.atVertex y = (p.first (firstWire m k b) ::
        (((x - 1000, 1000) :: (x - 1000, 0) :: (x + 10000, 0) :: l) ++
          [p.second ((diagram m k b).disk (firstWire m k b))])).getD y.2.val
          (p.first (firstWire m k b)) := by
    rw [← hl, ← hy]
    exact (List.getD_eq_getElem (l := p.word y.1) (n := y.2.val)
      (d := p.first y.1) (by simp [Paths.word, Nat.add_assoc])).symm
  dsimp only
  rw [pt _ rfl, pt _ rfl, h.root_index, h.exit_index]
  exact ⟨rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
