/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Corners
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Connections

/-!
# Signed arms, including absent ports

Each arm is read in its horizontal frame. The vertical arms are obtained by reflection.
An inactive port contributes no rectangle, no vacancy, and no imbalance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Diagram Logic

/-- Exchange the coordinate axes about the origin. -/
def transpose : Frame := ⟨(0, 0), true⟩

/-- The transposing frame acts by swapping the two coordinates. -/
@[simp] theorem transpose_at (p : Site) : transpose.atSite p = p.swap := by
  simp [transpose, Frame.atSite, Prod.swap]

/-- If the sound footprint `F` extends `C`, then transposing both footprints preserves the
extension. -/
theorem extends_transpose {F C : Footprint} (he : Extends F C) (hs : F.Sound) :
    Extends (F.place transpose.atSite) (C.place transpose.atSite) := by
  have hd := transpose.place_sound hs
  refine ⟨List.map_subset transpose.atSite he.included, ?_, ?_, ?_, fun _ => hd.1,
    fun z l b => .inl (hd.2 z l b)⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact List.mem_map_of_mem (he.sub hp)
  · intro z hz hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    rw [transpose_at] at hx
    exact List.mem_map_of_mem (he.sites p hp hx.symm)
  · intro z hz hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    rw [transpose_at] at hx
    exact List.mem_map_of_mem (he.holes p hp hx.symm)

/-- A signed arm with a flag indicating whether the port is active. -/
structure Band where
  arm : Arm
  live : Bool

namespace Band

/-- The arm must be valid whenever the port is active. -/
def Valid (d : Band) := d.live = true → d.arm.Valid

/-- The arm's pieces for an active port, or an empty list for an absent port. -/
def parts (d : Band) := if d.live then d.arm.pieces else []

/-- The arm's full footprint for the given bit if active, or an empty footprint otherwise. -/
def mark (d : Band) (b : Bool) := if d.live then d.arm.footprint b else (⟨[], []⟩ : Footprint)

/-- The arm's tip at the square for the given bit if active, or an empty footprint otherwise. -/
def stub (d : Band) (b : Bool) := if d.live then d.arm.tip b else (⟨[], []⟩ : Footprint)

/-- The signed bit at an active port, or no value at an inactive port. -/
def signal (d : Band) (b : Bool) : Port := if d.live then some (b ^^ d.arm.sign) else none

/-- The arm endpoint at the square, chosen according to the direction of travel. -/
def inner (d : Band) := if d.arm.inward then d.arm.stop else d.arm.start

/-- The arm endpoint at the wire midpoint, chosen according to the direction of travel. -/
def outer (d : Band) := if d.arm.inward then d.arm.start else d.arm.stop

variable {d : Band} {s : Signal}

/-- Every piece of a valid band has a basic patch. -/
theorem legal (h : d.Valid) : Legal d.parts := by
  unfold parts
  split
  · exact wire_legal _ (Arm.follows (h (by assumption)))
  · simp [Legal]

/-- For either bit the marked sites coincide in order with the combined cells of the band's
pieces. -/
theorem sites (d : Band) (b : Bool) : (d.mark b).sites = d.parts.flatMap Piece.cells := by
  unfold mark parts
  split
  · exact wire_sites _ _ _
  · rfl

/-- The marked footprint of a valid band is sound for either bit. -/
theorem sound (h : d.Valid) (b : Bool) : (d.mark b).Sound := by
  unfold mark
  split
  · exact fill_sound _ (Arm.follows (h (by assumption))) _
  · exact ⟨List.nodup_nil, fun _ h => by contradiction⟩

/-- For a valid band and either bit, the marked footprint extends the corresponding stub. -/
theorem extend (h : d.Valid) (b : Bool) : Extends (d.mark b) (d.stub b) := by
  have hs := sound h b
  by_cases hl : d.live = true
  · simp only [mark, stub, hl, ↓reduceIte] at hs ⊢
    have hc := Arm.shape (h hl) b
    exact ⟨fill_included _ _ _, hc.sub,
      fun z hz h₁ => (hc.bounds z hz).2.2.2.2 h₁.1,
      fun z hz h₁ => hc.near z hz h₁.1, fun _ => hs.1, fun z l r => .inl (hs.2 z l r)⟩
  · simp only [mark, stub, hl]
    exact Extends.refl fun _ hm => hm

/-- Every marked site of a valid band lies in the gate region with `|x + 2y| ≤ 10` and `|y| ≤
60`. Its first coordinate is negative for an inward arm and at least `i + 2` otherwise. -/
theorem bounds (h : d.Valid) (b : Bool) (z : Site) (hz : z ∈ (d.mark b).sites) :
    region z ∧ (z.1 + 2 * z.2).natAbs ≤ 10 ∧ z.2.natAbs ≤ 60 ∧
    (if d.arm.inward then z.1 < 0 else (d.arm.i : ℤ) + 2 ≤ z.1) := by
  unfold mark at hz
  split at hz
  · obtain ⟨a, c, e, f, _⟩ := (Arm.shape (h (by assumption)) b).bounds z hz
    exact ⟨a, c, e, f⟩
  · contradiction

/-- If a marked hole of a valid band has first coordinate `95`, the arm is outward, its port
carries false and the second coordinate is `-46` or `-47`. -/
theorem east (h : d.Valid) (b : Bool) (z : Site) (hz : z ∈ (d.mark b).holes)
    (hx : z.1 = 95) : d.arm.inward = false ∧ d.signal b = some false ∧
      (z.2 = -46 ∨ z.2 = -47) := by
  unfold mark at hz
  split at hz
  · rename_i hl
    obtain ⟨h₁, h₂, h₃⟩ := (Arm.shape (h hl) b).east z hz hx
    exact ⟨h₁, by simp [signal, hl, h₂], h₃⟩
  · contradiction

/-- For a valid inward band whose port carries false, both `(-96, 49)` and `(-96, 50)` are
marked holes. -/
theorem west (h : d.Valid) (b : Bool) (hi : d.arm.inward = true) (hs : d.signal b = some false) :
    (-96, 49) ∈ (d.mark b).holes ∧ (-96, 50) ∈ (d.mark b).holes := by
  unfold signal at hs
  split at hs
  · rename_i hl
    rw [mark, ite_eq_left hl]
    exact (Arm.shape (h hl) b).west hi (Option.some.inj hs)
  · contradiction

/-- For a valid band the flux of any signal is its value at the start minus its value at the
stop if active, and zero otherwise. -/
theorem flux_eq (h : d.Valid) (s : Signal) : flux s d.parts =
    if d.live then ((s d.arm.start).toNat : ℤ) - (s d.arm.stop).toNat else 0 := by
  unfold parts
  split
  · rename_i hl
    rw [Arm.pieces, wire_flux _ false (Arm.follows (h hl)), Arm.endpoint (h hl)]
  · rfl

/-- For a valid active band, a signal giving all pieces allowed codes has outer value equal to
the inner value toggled by the arm's sign. -/
theorem allowed (h : d.Valid) (ha : Allowed s d.parts) (hl : d.live = true) :
    s d.outer = (s d.inner ^^ d.arm.sign) := by
  rw [parts, ite_eq_left hl] at ha
  have he := wire_allowed (Arm.follows (h hl)) ha
  rw [Arm.endpoint (h hl)] at he
  change s d.arm.stop = (s d.arm.start ^^ d.arm.sign) at he
  unfold outer inner
  split
  · rw [he, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · exact he

/-- If the band is valid and the signal reads its mark for `b` and agrees with the source phase
whenever active, it fills the pieces and, when active, reaches the source phase toggled by the
sign at the stop. -/
theorem realize (h : d.Valid) (b : Bool) (hr : Reads s (d.mark b))
    (hi : d.live = true → s d.arm.start = d.arm.source b) :
    Filled s d.parts ∧ (d.live = true → s d.arm.stop = (d.arm.source b ^^ d.arm.sign)) := by
  by_cases hl : d.live = true
  · have hd := (sound h b).1
    rw [mark, ite_eq_left hl] at hr hd
    have he := wire_filled (Arm.follows (h hl)) _ hr hd (hi hl)
    rw [Arm.endpoint (h hl)] at he
    rw [parts, ite_eq_left hl]
    exact ⟨he.1, fun _ => he.2⟩
  · simp [parts, hl, Filled]

/-- For a valid active outward band, a signal reading its mark for `b` has outer value equal to
`b` toggled by the sign. -/
theorem output (h : d.Valid) (b : Bool) (hr : Reads s (d.mark b)) (hi : d.arm.inward = false)
    (hl : d.live = true) : s d.outer = (b ^^ d.arm.sign) := by
  let t : Signal := fun z => if z = d.arm.start then b else s z
  have ht : Reads t (d.mark b) := by
    intro z hz
    have hne : z ≠ d.arm.start := by
      intro he
      subst z
      have hx := (bounds h b _ hz).2.2.2
      simp only [Arm.start, hi, Bool.false_eq_true, ↓reduceIte] at hx
      omega
    rw [show t z = s z from ite_eq_right hne]
    exact hr z hz
  have he := (realize h b ht (by simp [Arm.source, hi, t])).2 hl
  have hn : d.arm.stop ≠ d.arm.start := by
    have hv := h hl
    simp only [Arm.start, Arm.stop, hi, Bool.false_eq_true, ↓reduceIte, ne_eq, Prod.mk.injEq]
    unfold Arm.Valid at hv
    omega
  rw [outer, hi]
  simpa only [t, ite_eq_right hn, Arm.source, hi, Bool.false_eq_true, ↓reduceIte] using he

end Band

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
