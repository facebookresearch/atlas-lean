/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.City

/-!
# Incidence cables of a rectangular array

The two binary disks of an outgoing position are shared with the
following position on its ring. The two cables of a seam disk use
different local coordinates for the same square. Their translations
agree and the disk permutation interchanges the two arms there.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Tiles Lanes Positions Schedule Incidence Arm

variable {m k : ℕ} {b : List Bool}

private def socket (z : Z) (s : Socket) : Socket := ⟨s.pose.shift z, s.mouth⟩

/-- Translate a passage by a displacement in squares. -/
def pass (z : Z) (r : Run) : Run := ⟨r.pose.shift z, r.part, r.rev⟩

/-- Translate a cable by an offset measured in squares. -/
def transport (z : Z) (c : Cable) : Cable :=
  ⟨c.start.shift z, c.src, c.runs.map (pass z), c.stop.shift z, c.dst⟩

private theorem fits_shift (z : Z) {s t : Socket} {l : List Run} (h : Fits s t l) :
    Fits (socket z s) (socket z t) (l.map (pass z)) := by
  have meet (x y : Socket) (e : Meets x y) : Meets (socket z x) (socket z y) := by
    exact ⟨(congrArg (z + ·) e.1).trans (add_assoc ..).symm, e.2⟩
  induction l generalizing s with
  | nil => exact meet _ _ h
  | cons r l ih =>
    obtain ⟨h₁,h₂⟩ := (show Meets s r.input ∧ Fits r.output t l from h)
    exact ⟨meet _ _ h₁, ih h₂⟩

/-- Transport translates every passage and the receiving sector. -/
theorem tail_shift (z : Z) (c : Cable) :
    tailStamps (transport z c) = (tailStamps c).map (slide z) := by
  simp only [tailStamps, transport, List.map_append, List.map_map]
  rfl

/-- The incidence type for a fixed rectangle and mask. -/
abbrev Line (m k : ℕ) (b : List Bool) := Arm (active (m := m) (k := k) b)

/-- For any dimensions `m` and `k` and mask `b`, enumerate the arms of all positions, with
clause arms only at positions where `active b` holds. -/
noncomputable instance instFintypeLine (m k : ℕ) (b : List Bool) : Fintype (Line m k b) :=
  Fintype.ofFinite _

/-- Diagram of the incidence system with the scheduled disks. -/
noncomputable def diagram (m k : ℕ) (b : List Bool) : Switch.Diagram (Line m k b) :=
  system Positions.next (disks b)

/-- Placement of a binary cable. -/
def ring (b : List Bool) (x : Index m k) (i : Fin 4) : Cable :=
  transport (offset x.1) (binary x.2 (active b x) i)

/-- Placement of an internal clause or seam cable. -/
def link (b : List Bool) (a : Entry m k) : Cable :=
  transport (offset a.1) (border (flags b a.1) a.2)

/-- The cable of each incidence, in global square addresses. -/
noncomputable def route : Line m k b → Cable
  | innerOut x => ring b x 0
  | outerOut x => ring b x 1
  | clause x => link b ((seatEquiv b).symm x).val
  | outerIn x => ring b x 2
  | innerIn x => ring b x 3

/-- The incidence belonging to a surviving occurrence. -/
noncomputable def spoke (b : List Bool) (a : Occ m k) : Line m k b :=
  clause (seatEquiv b a)

/-- The cable of a surviving occurrence is its translated clause cable. -/
theorem spoke_link (b : List Bool) (a : Occ m k) : route (spoke b a) = link b a.val := by
  simp [spoke, route]

/-- A disk step at a clause cable follows the entry schedule. -/
theorem spoke_step (b : List Bool) (a : Occ m k) :
    (diagram m k b).t (spoke b a) = spoke b (move a) :=
  congrArg clause (disks_apply b a)

/-- The source at a live occurrence occupies the middle sector of the
five-arm switch at that position. -/
theorem live_source (x : {x : Index m k // active b x}) :
    (route (clause x)).start = (origin x.val.2).shift (offset x.val.1) ∧
    (route (clause x)).src = .five 2 := by
  obtain ⟨a, rfl⟩ := (seatEquiv b).surjective x
  rw [← spoke, spoke_link]
  have h := starts (flags b a.val.1) a.val.2
  exact ⟨congrArg (fun p : Pose => p.shift (offset a.val.1)) h.1, h.2⟩

/-- All cables of the diagram fit from switch to disk. -/
theorem route_fits (e : Line m k b) :
    Fits (route e).fromArm (route e).toArm (route e).runs := by
  have h (x : Index m k) (i : Fin 4) :
      Fits (ring b x i).fromArm (ring b x i).toArm (ring b x i).runs :=
    fits_shift (offset x.1) (binary_fit x.2 (active b x) i)
  cases e with
  | innerOut x => exact h x 0
  | outerOut x => exact h x 1
  | outerIn x => exact h x 2
  | innerIn x => exact h x 3
  | clause x =>
    obtain ⟨a, rfl⟩ := (seatEquiv b).surjective x
    rw [← spoke, spoke_link]
    exact fits_shift (offset a.val.1) (fit (flags b a.val.1) a.val.2)

/-- One step of the switch rotation gives the next sector without
changing the start pose. -/
theorem route_front (e : Line m k b) :
    let f := (diagram m k b).s e
    (route f).start = (route e).start ∧ (route f).src = (route e).src.succ := by
  cases e with
  | innerOut x | outerIn x | innerIn x =>
    refine ⟨rfl, ?_⟩
    simp only [diagram, system, rotate, Equiv.coe_fn_mk, route, ring, transport, binary]
    cases active b x <;> rfl
  | outerOut x =>
    change (route (middle (active b) x true)).start = (ring b x 1).start ∧
      (route (middle (active b) x true)).src = (branch (active b x) 1).succ
    by_cases hx : active b x = true
    · rw [middle, dite_eq_left hx, hx]
      exact live_source ⟨x, hx⟩
    · rw [middle, dite_eq_right hx]
      change _ ∧ branch (active b x) 2 = _
      rw [Bool.eq_false_iff.mpr hx]
      exact ⟨rfl, rfl⟩
  | clause x =>
    have hx := live_source x
    change (ring b x.val 2).start = _ ∧ branch (active b x.val) 2 = _
    rw [x.property, hx.1, hx.2]
    exact ⟨rfl, rfl⟩

private abbrev Across (a d : Cable) :=
  d.stop = a.stop ∧ d.dst = a.dst.succ

private theorem pair (x : Index m k) (i : Fin 4) (hi : i.val < 2) :
    Across (ring b x i) (ring b (Positions.next x) (3 - i)) := by
  have h := binary_pair x.2 (active b x) (active b (Positions.next x)) i hi
  exact ⟨congrArg (fun p : Pose => p.shift (offset x.1)) h.1, h.2⟩

private theorem inverse_pair (x : Index m k) (i : Fin 4) (hi : i.val < 2) :
    Across (ring b x (3 - i)) (ring b (Positions.next.symm x) i) := by
  have h := pair (b := b) (Positions.next.symm x) i hi
  rw [Equiv.apply_symm_apply] at h
  refine ⟨h.1.symm, ?_⟩
  rw [h.2]
  change Sink.double (3 - i) = (Sink.double (3 - i)).succ.succ
  simp [Sink.succ]

private theorem transport_add (z w : Z) (c : Cable) :
    transport z (transport w c) = transport (z + w) c := by
  have h (r : Run) : pass z (pass w r) = pass (z + w) r := by simp [pass, Pose.shift, add_assoc]
  simp [transport, Pose.shift, Function.comp_def, h, add_assoc]

/-- For an enabled slot, the next cable at the receiving disk in
coordinates of the current cell. A pin returns the original cable. -/
def partner (a : Mode) : Slot → Cable
  | .body i => body (a.pos || a.neg) a.neg (turn i)
  | .west t => if a.west then border a (.west t) else
      transport (0, -124) (lane false false false false (code (.east t)))
  | .east t => if a.east then border a (.east t) else
      transport (0, 124) (lane false false false false (code (.west t)))
  | .north t => transport (-114, 0) (border a (.south t))
  | .south t => transport (114, 0) (border a (.north t))

/-- For a used entry the next slot in the rectangle gives the local
partner translated by the current cell's offset. -/
theorem link_step (b : List Bool) (x : Entry m k) (hx : Used x) :
    link b (step x) = transport (offset x.1) (partner (flags b x.1) x.2) := by
  rcases x with ⟨⟨i, j⟩, a | t | t | t | t⟩
  · rfl
  · by_cases h : j.val = 0
    · simp [link, step, partner, flags, mode, h]
    · have h' : j.val - 1 + 1 ≠ k := by omega
      simp only [link, step, ne_eq, h, not_false_eq_true, ↓reduceDIte, border, flags, mode,
        h', decide_false, partner, Bool.false_eq_true, ↓reduceIte, transport_add]
      apply congrArg (fun z => transport z _)
      simp [offset, Prod.ext_iff]
      omega
  · by_cases h : j.val + 1 < k
    · simp only [link, step, h, ↓reduceDIte, border, flags, mode, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, decide_false, partner, h.ne, Bool.false_eq_true, ↓reduceIte,
        transport_add]
      apply congrArg (fun z => transport z _)
      simp [offset, Prod.ext_iff]
      omega
    · simp [link, step, partner, flags, mode, show j.val + 1 = k by omega]
  all_goals rw [Used] at hx
  · simp only [link, step, ne_eq, hx, not_false_eq_true, ↓reduceDIte, border, partner,
      transport_add]
    apply congrArg (fun z => transport z _)
    simp [offset, Prod.ext_iff]
    omega
  · simp only [link, step, hx, ↓reduceDIte, border, partner, transport_add]
    apply congrArg (fun z => transport z _)
    simp [offset, Prod.ext_iff]
    omega

private theorem disk_turn (f : Mode) (l : Slot) (h : enabled f (code l)) :
    Across (border f l) (partner f l) := by
  cases l with
  | body i => exact body_turn i
  | west t =>
    simp only [partner, border]
    cases hw : f.west <;> cases t <;>
      first | exact ⟨rfl, rfl⟩ | simp [enabled, hw, Schedule.code] at h
  | east t =>
    simp only [partner, border]
    cases hw : f.east <;> cases t <;>
      first | exact ⟨rfl, rfl⟩ | simp [enabled, hw, Schedule.code] at h
  | north t | south t => cases t <;> exact ⟨rfl, rfl⟩

/-- The local slot filter has exactly the scheduled boundary rule. -/
theorem enabled_iff (b : List Bool) (u : Positions.Box m k) (l : Slot) :
    enabled (flags b u) (code l) ↔ Used (u, l) := by
  rw [← atEntry_iff b, atEntry, active_select]
  rfl

/-- One step of the disk permutation reaches the next sector at the same pose. -/
theorem route_rear (e : Line m k b) :
    let f := (diagram m k b).t e
    (route f).stop = (route e).stop ∧ (route f).dst = (route e).dst.succ := by
  cases e with
  | innerOut x => exact pair (b := b) x 0 (by decide)
  | outerOut x => exact pair (b := b) x 1 (by decide)
  | outerIn x => exact inverse_pair (b := b) x 1 (by decide)
  | innerIn x => exact inverse_pair (b := b) x 0 (by decide)
  | clause x =>
    obtain ⟨a, rfl⟩ := (seatEquiv b).surjective x
    change Across (route (spoke b a)) (route ((diagram m k b).t (spoke b a)))
    rw [spoke_step, spoke_link, spoke_link, Schedule.move, link_step b _ a.property]
    have h := disk_turn _ _ ((enabled_iff b a.val.1 a.val.2).mpr a.property)
    exact ⟨congrArg (fun p : Pose => p.shift (offset a.val.1)) h.1, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
