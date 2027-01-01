/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Crossing
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Expansion

/-!
# Dilating the instruction drawing

The logical grid uses integer coordinates and every segment is axial.
Place its original nodes at pitch twelve. Place the nodes of the binary
subdivision at their prescribed offsets on the resulting segment and use
the remaining locations for straight spacers. Only the original endpoints
can be shared by different segments.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- Scaling by twelve leaves five tiles before the first logical node and six after the last. -/
def dilate (p : Point) : Point := (12 * p.1 + 5, 12 * p.2 + 5)

namespace Tile.Run

variable {r s : Tile.Run}

/-- Scaled segment in tile coordinates. -/
def scaled (r : Tile.Run) : Tile.Run := ⟨dilate r.a, dilate r.b⟩

/-- Number of unit steps in the scaled segment. -/
def pitch (r : Tile.Run) : ℕ :=
  12 * ((r.b.1 - r.a.1).natAbs + (r.b.2 - r.a.2).natAbs)

/-- Position at offset `k` along a scaled axial run. -/
def locate (r : Tile.Run) (k : ℕ) : Point :=
  let p := dilate r.a
  if r.a.1 < r.b.1 then (p.1 + k, p.2) else if r.b.1 < r.a.1 then (p.1 - k, p.2)
  else if r.a.2 < r.b.2 then (p.1, p.2 + k) else (p.1, p.2 - k)

/-- Tile of the node with index `j` in this segment's subdivision. -/
def node (r : Tile.Run) (w : Wire) (j : ℕ) : Point := r.locate (w.pos r.pitch j)

theorem long (hr : r.axial) : 12 ≤ r.pitch := by
  simp [axial] at hr
  unfold pitch
  omega

/-- Scaling leaves the interval-separation certificate valid. -/
theorem scale_compatible (h : r.compatible s) : r.scaled.compatible s.scaled := by
  have mn (a b : ℤ) : min (12 * a + 5) (12 * b + 5) = 12 * min a b + 5 := by omega
  have mx (a b : ℤ) : max (12 * a + 5) (12 * b + 5) = 12 * max a b + 5 := by omega
  have eq (a b : Point) : dilate a = dilate b ↔ a = b := by
    simp only [dilate, Prod.ext_iff]
    omega
  have lt (a b : ℤ) : 12 * a + 5 < 12 * b + 5 ↔ a < b := by omega
  have same (a b : ℤ) : 12 * a + 5 = 12 * b + 5 ↔ a = b := by omega
  simp only [compatible, Box.apart, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    scaled, eq, box] at h ⊢
  simpa only [dilate, mn, mx, lt, same] using! h

theorem locate_zero (r : Tile.Run) : r.locate 0 = dilate r.a := by
  unfold locate
  split_ifs <;> simp

theorem locate_pitch (hr : r.axial) : r.locate r.pitch = dilate r.b := by
  simp [axial] at hr
  simp only [locate, pitch, dilate]
  split_ifs <;> apply Prod.ext <;> dsimp only <;> omega

theorem locate_inj (r : Tile.Run) : Function.Injective r.locate := by
  intro j k h
  unfold locate at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem inside (hr : r.axial) {k : ℕ} (hk : k ≤ r.pitch) : r.scaled.box.Has (r.locate k) := by
  simp [axial] at hr
  unfold pitch at hk
  unfold locate
  split_ifs <;> simp only [Box.Has, scaled, box, dilate] <;> omega

/-- Two distinct compatible segments meet only at terminal offsets after dilation. -/
theorem meet (h : r.compatible s) (hr : r.axial) (hs : s.axial) {j k : ℕ}
    (hj : j ≤ r.pitch) (hk : k ≤ s.pitch) (he : r.locate j = s.locate k) :
    (j = 0 ∨ j = r.pitch) ∧ (k = 0 ∨ k = s.pitch) := by
  obtain ⟨a, b⟩ := meeting (scale_compatible h) (inside hr hj) (he.symm ▸ inside hs hk)
  rw [he] at b
  change r.locate j = dilate r.a ∨ r.locate j = dilate r.b at a
  change s.locate k = dilate s.a ∨ s.locate k = dilate s.b at b
  rw [← locate_zero, ← locate_pitch hr] at a
  rw [← locate_zero, ← locate_pitch hs] at b
  exact ⟨a.imp (fun e => r.locate_inj e) (fun e => r.locate_inj e),
    b.imp (fun e => s.locate_inj e) (fun e => s.locate_inj e)⟩

/-- Every step is on exactly one of the half-open links, which partitions
all spacers as well as the initial endpoint of each link. -/
theorem link_unique (hr : r.axial) (w : Wire) {k : ℕ} (hk : k < r.pitch) :
    ∃! j : Fin w.count, w.pos r.pitch j.val ≤ k ∧ k < w.pos r.pitch (j.val + 1) := by
  obtain ⟨start, finish, step⟩ := w.positions (long hr)
  let j := Nat.findGreatest (fun i => w.pos r.pitch i ≤ k) w.count
  obtain ⟨hj, below, above⟩ := Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest (fun i => w.pos r.pitch i ≤ k) w.count = j from rfl)
  have low : w.pos r.pitch j ≤ k := by
    by_cases hz : j = 0
    · rw [hz, start]; omega
    exact below hz
  have hlt : j < w.count := lt_of_le_of_ne hj fun he => by rw [he, finish] at low; omega
  have high : k < w.pos r.pitch (j + 1) := not_le.mp (above (n := j + 1) (by omega) hlt)
  refine ⟨⟨j, hlt⟩, ⟨low, high⟩, ?_⟩
  rintro ⟨l, hl⟩ ⟨a, b⟩
  apply Fin.ext
  change l = j
  change w.pos r.pitch l ≤ k at a
  change k < w.pos r.pitch (l + 1) at b
  apply le_antisymm (le_of_not_gt (fun e => above e hl.le a))
  by_contra! e
  have grow (u : ℕ) (hu : l < u) (hu' : u ≤ w.count) : k < w.pos r.pitch u := by
    induction u, hu using Nat.le_induction with
    | base => exact b
    | succ u _ ih => exact lt_trans (ih (by omega)) (step u hu')
  exact (not_lt_of_ge low) (grow j e hj)

theorem node_ends (hr : r.axial) (w : Wire) :
    r.node w 0 = dilate r.a ∧ r.node w w.count = dilate r.b := by
  obtain ⟨a, b, -⟩ := w.positions (long hr)
  rw [node, node, a, b, locate_zero, locate_pitch hr]
  exact ⟨rfl, rfl⟩

theorem node_inj (hr : r.axial) (w : Wire) {j k : ℕ} (hj : j ≤ w.count) (hk : k ≤ w.count)
    (he : r.node w j = r.node w k) : j = k := by
  have step := (w.positions (long hr)).2.2
  have inc (a b : ℕ) (lt : a < b) (hb : b ≤ w.count) : w.pos r.pitch a < w.pos r.pitch b := by
    induction b, lt using Nat.le_induction with
    | base => exact step a hb
    | succ b _ ih => exact lt_trans (ih (by omega)) (step b hb)
  have eq := r.locate_inj he
  rcases lt_trichotomy j k with h | e | h
  · exact (ne_of_lt (inc j k h hk) eq).elim
  · exact e
  · exact (ne_of_lt (inc k j h hj) eq.symm).elim

end Tile.Run

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
