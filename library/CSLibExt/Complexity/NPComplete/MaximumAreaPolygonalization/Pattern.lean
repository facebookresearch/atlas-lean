/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.RunTable

/-!
# Coverage and limits of the routing table

Reserve one square for each variable position. In the rest of the
chart, separate the binary passages, internal clause routes, and
possible boundary routes. The west and east pins are alternatives
to the seam disks. A mask common to both alternatives suffices for
testing separation from internal routes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Tiles Spin Lanes Positions Schedule

/-- A list of the variables of a cell. -/
def bits : List Clauses.Bit :=
  [.w, .n, .e, .s, .c, .r, .u, .d, .cf, .cg, .ch, .rf, .rg, .rh, .sf, .sg, .sh]

/-- List of positions in variable order. -/
def allPositions : List Place :=
  bits.flatMap fun b => (List.finRange (size b)).map (Sigma.mk b)

/-- A marker for the entire switch. The four or five individual
source shares will replace it. -/
def marker (p : Place) : Stamp := ⟨origin p, .first (.five 0)⟩

/-- The passage and disk shares of a cable. -/
def tailStamps (c : Cable) := c.runs.map Run.stamp ++ [⟨c.stop, .last c.dst⟩]

/-- The variable rings up to the choice of four or five arms at each switch. -/
def skeleton : List Stamp :=
  allPositions.flatMap fun p =>
    marker p :: ((List.finRange 4).flatMap fun k => tailStamps (binary p false k))

/-- All the internal clause routes except for the source sectors. -/
def localRoutes (live neg : Bool) :=
  (List.finRange 99).flatMap fun i => tailStamps (body live neg i)

/-- Signs and sides in the eight boundary slots, before suppressing
occurrences facing away from the rectangle. -/
def sides : List Slot :=
  [.west false, .west true, .east false, .east true, .north true, .north false,
    .south true, .south false]

/-- Shares in the enabled seam routes and the two kinds of pins. -/
def borderRoutes (a : Mode) :=
  (sides.filter fun l => enabled a (code l)).flatMap fun l => tailStamps (border a l)

/-- Skeleton, internal routes, and boundary routes in this order. -/
def plan (a : Mode) := skeleton ++ localRoutes (a.pos || a.neg) a.neg ++ borderRoutes a

private def rim (w e n s : Bool) := borderRoutes ⟨false, false, w, e, n, s⟩

private def rimMask :=
  let m := fun w e => (scan (rim w e false false)).data
  ((m true true).mix (m true false)).mix ((m false true).mix (m false false))

private theorem rim_eq (a : Mode) : borderRoutes a = rim a.west a.east a.north a.south := by
  unfold rim borderRoutes
  apply List.flatMap_congr
  intro x h
  cases x <;> first | rfl | simp [sides] at h

private theorem rim_ok (a : Mode) :
    Compatible (↑(borderRoutes a)) ∧ Covers rimMask ↑(borderRoutes a) := by
  rw [rim_eq]
  have ok (w e n s : Bool) : (scan (rim w e n s)).good := by
    cases w <;> cases e <;> cases n <;> cases s <;> decide +kernel
  refine ⟨(scan_ok _).2 (ok ..), ?_⟩
  have h (w : Bool) : Covers ((scan (rim w true false false)).data.mix
      (scan (rim w false false false)).data) ↑(rim w a.east false false) := by
    have h := (scan_ok (rim w true false false)).1.choice
      (scan_ok (rim w false false false)).1 a.east
    cases he : a.east <;> rw [he] at h <;> exact h
  have hm : Covers rimMask ↑(rim a.west a.east false false) := by
    have h' := (h true).choice (h false) a.west
    cases hw : a.west <;> rw [hw] at h' <;> exact h'
  intro b hb
  apply hm b
  rw [Multiset.mem_coe, rim, borderRoutes, List.mem_flatMap] at hb ⊢
  obtain ⟨l, hl, ht⟩ := hb
  refine ⟨l, ?_, ?_⟩
  · simp only [List.mem_filter] at hl ⊢
    refine ⟨hl.1, ?_⟩
    revert hl
    rcases a with ⟨_, _, w, e, n, s⟩
    cases l with
    | body i => simp [sides]
    | west t | east t | north t | south t =>
      cases t <;> simp [enabled, Schedule.code]
  · cases l <;> exact ht

private def coreCheck (live neg : Bool) :=
  let l := skeleton ++ localRoutes live neg
  (scan l).good ∧ (scan l).data.apart rimMask

private instance instDecidableCoreCheck (live neg : Bool) : Decidable (coreCheck live neg) := by
  unfold coreCheck
  dsimp only
  infer_instance

-- The scan folds over the stamps in the fixed cell template.
set_option maxRecDepth 32768 in
private theorem absent : coreCheck false false := by decide +kernel

set_option maxRecDepth 32768 in
private theorem positive : coreCheck true false := by decide +kernel

set_option maxRecDepth 32768 in
private theorem negative : coreCheck true true := by decide +kernel

private theorem core_ok (a : Mode) : coreCheck (a.pos || a.neg) a.neg := by
  cases a.pos <;> cases a.neg
  · exact absent
  · exact negative
  · exact positive
  · exact negative

/-- For any mask and boundary flags the plan uses distinct shares and
only one glyph per square. -/
theorem plan_ok (a : Mode) : Compatible ↑(plan a) := by
  have h := core_ok a
  unfold coreCheck at h
  rw [plan, ← Multiset.coe_add]
  exact combine ((scan_ok _).2 h.1) (rim_ok a).1 (scan_ok _).1 (rim_ok a).2 h.2

/-- A share strictly inside the cell grid. -/
def inner (t : Stamp) := 0 < t.pose.addr.1 ∧ t.pose.addr.1 < 114 ∧
  0 < t.pose.addr.2 ∧ t.pose.addr.2 < 124

/-- Decide whether the address `(i, j)` of a stamp satisfies `0 < i < 114` and `0 < j < 124`. -/
instance instDecidableInner (t : Stamp) : Decidable (inner t) := by unfold inner; infer_instance

/-- The possible edge squares, including shared disks just beyond
the east and south limits. -/
def region (a : Mode) (t : Stamp) : Prop :=
  let i := t.pose.addr.1
  let j := t.pose.addr.2
  inner t ∨
  (j = 0 ∧ (i = 60 ∨ i = 85) ∧
    (if a.west then i = 85 ∧ t.pose.spin = south ∧ t.part = .last .pin
     else t.pose.spin = east ∧ t.part = .last (.two 0))) ∨
  (j = 124 ∧ (i = 60 ∨ i = 85) ∧ t.pose.spin = east ∧ t.part = .last (.two 1)) ∨
  (i = 0 ∧ (j = 4 ∨ j = 8) ∧ t.pose.spin = north ∧ t.part = .last (.two 1)) ∨
  (i = 114 ∧ (j = 4 ∨ j = 8) ∧ t.pose.spin = north ∧ t.part = .last (.two 0))

/-- For a mode `a` and stamp `t`, decide whether `t` is interior or meets one of the boundary
address, spin, and part conditions in `region a t`. -/
instance instDecidableRegion (a : Mode) (t : Stamp) : Decidable (region a t) := by
  unfold region
  dsimp only
  infer_instance

private theorem border_region (a : Mode) :
    ∀ t ∈ borderRoutes a, region a t := by
  rw [rim_eq]
  have he : ∀ t, region a t ↔ region ⟨false,false,a.west,a.east,a.north,a.south⟩ t :=
    fun _ => Iff.rfl
  simp only [he]
  cases a.west <;> cases a.east <;> cases a.north <;> cases a.south <;> decide +kernel

-- Iterate over a whole list of addresses in one fixed cell.
set_option maxRecDepth 32768 in
private theorem inner_skeleton : ∀ t ∈ skeleton, inner t := by decide +kernel

set_option maxRecDepth 32768 in
private theorem inner_body (live neg : Bool) : ∀ t ∈ localRoutes live neg, inner t := by
  cases live <;> cases neg <;> decide +kernel

/-- The plan lies inside the stated region, with only the indicated
seam pieces and pin on its four outer lines. -/
theorem plan_region {a : Mode} {t : Stamp} (h : t ∈ plan a) : region a t := by
  rcases List.mem_append.mp h with h | h
  · left
    rcases List.mem_append.mp h with h | h
    · exact inner_skeleton t h
    · exact inner_body _ _ t h
  · exact border_region a t h

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
