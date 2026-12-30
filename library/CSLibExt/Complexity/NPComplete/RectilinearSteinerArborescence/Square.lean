/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Star

/-!
# The complete local geometric witness

For a valid star, the central square and its incident arms extend the six-step collar for any
code and column masks. For each listed filling the resulting figure satisfies the border
conditions for the corresponding signed port profile.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Logic

/-- Exchanging the coordinates of a site in the gate region keeps it in that region. -/
theorem region_swap {p : Site} (h : region p) : region p.swap := by
  simp only [region, Prod.swap] at h ⊢
  rw [add_comm (2 * p.2), add_comm p.2]
  exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩

private theorem cross {d e : Band} (hd : d.Valid) (he : e.Valid) (b c : Bool) :
    Apart (d.mark b) ((e.mark c).place transpose.atSite) := by
  refine apart_cross (fun z hz => (Band.bounds hd b z hz).2.1) ?_
  intro z hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  rw [transpose_at, Prod.swap, add_comm]
  exact (Band.bounds he c p hp).2.1

private theorem opposite {d e : Band} (hd : d.Valid) (he : e.Valid)
    (hin : d.arm.inward = true) (hout : e.arm.inward = false) (b c : Bool) :
    Apart (d.mark b) (e.mark c) := by
  intro p hp q hq hn
  have hl := (Band.bounds hd b p hp).2.2.2
  have hr := (Band.bounds he c q hq).2.2.2
  rw [ite_eq_left hin] at hl
  rw [ite_eq_right (by simp [hout] : ¬e.arm.inward = true)] at hr
  unfold Near at hn
  omega

private theorem swap_apart {F G : Footprint} (h : Apart F G) :
    Apart (F.place transpose.atSite) (G.place transpose.atSite) := by
  intro p hp q hq hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  rw [transpose_at, transpose_at] at hn ⊢
  have ht := h x hx y hy hn.symm
  exact ⟨ht.1.symm, ht.2.symm⟩

namespace Star

variable {a : Star} {k : ℕ} {cols : List ℕ}

private theorem extension (h : a.Valid) (k : ℕ) (cols : List ℕ) :
    Extends (a.figure k cols) (collar a.g k cols) := by
  rw [collar_eq h]
  apply (Extends.refl (F := ofCols a.g cols) (List.filter_subset_self _)).join
  · have hs := extends_transpose (Band.extend h.south (k.testBit 1)) (Band.sound h.south _)
    have hn := extends_transpose (Band.extend h.north (k.testBit 3)) (Band.sound h.north _)
    apply ((Band.extend h.west _).join hs (cross h.west h.south _ _)).join
      ((Band.extend h.east _).join hn (cross h.east h.north _ _))
    exact ((opposite h.west h.east rfl rfl _ _).join_right (cross h.west h.north _ _)).join_left
      ((cross h.east h.south _ _).symm.join_right
        (swap_apart (opposite h.south h.north rfl rfl _ _)))
  · apply apart_center
    intro z hz
    have := h.coords z hz
    omega

private theorem extreme {d e : Band} (hd : d.Valid) (he : e.Valid) (hin : d.arm.inward = true)
    (b c : Bool) (z : Site) (hz : z ∈ (d.mark b).holes ∨ z ∈ (e.mark c).holes) (hx : z.1 = 95) :
    e.signal c = some false ∧ (z.2 = -46 ∨ z.2 = -47) := by
  rcases hz with h | h
  · exact (Bool.false_ne_true ((Band.east hd b z h hx).1.symm.trans hin)).elim
  · exact (Band.east he c z h hx).2

/-- For a valid star and a code and column masks listed together in the square's fillings, the
figure satisfies the border conditions for the signed profile of the code. -/
theorem border (h : a.Valid) (hk : (k, cols) ∈ a.g.fills) :
    Border (a.figure k cols) (a.profile k) := by
  have ht := extension h k cols
  have ho := ht.sound (collar_sound a.g h.member k cols hk)
  have hsmall (z) (hz : z ∈ (ofCols a.g cols).holes) : z.1 ≤ 4 ∧ z.2 ≤ 4 := by
    have hc := h.coords z (List.filter_subset_self a.g.cells hz)
    exact ⟨hc.2.1, hc.2.2.2⟩
  have hy (d : Band) (hd : d.Valid) (b : Bool) (z) (hz : z ∈ (d.mark b).holes) :
      z.2.natAbs ≤ 60 := (Band.bounds hd b _ ((Band.extend hd b).included hz)).2.2.1
  refine ⟨?_, ht.included, ho, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [figure, join, place, List.mem_append, List.mem_map] at hz
    rcases hz with hz | ((hw | ⟨p, hs, rfl⟩) | (he | ⟨p, hn, rfl⟩))
    · have := h.coords z hz
      unfold region
      omega
    · exact (Band.bounds h.west _ _ hw).1
    · rw [transpose_at]; exact region_swap (Band.bounds h.south _ _ hs).1
    · exact (Band.bounds h.east _ _ he).1
    · rw [transpose_at]; exact region_swap (Band.bounds h.north _ _ hn).1
  · intro z hz hx
    simp only [figure, join, place, List.mem_append, List.mem_map] at hz
    rcases hz with hz | ((hw | ⟨p, hs, rfl⟩) | (he | ⟨p, hn, rfl⟩))
    · have := hsmall z hz; omega
    · exact extreme h.west h.east rfl (k.testBit 0) (k.testBit 2) z (.inl hw) hx
    · have := hy _ h.south _ p hs; rw [transpose_at, Prod.swap] at hx; omega
    · exact extreme h.west h.east rfl (k.testBit 0) (k.testBit 2) z (.inr he) hx
    · have := hy _ h.north _ p hn; rw [transpose_at, Prod.swap] at hx; omega
  · intro z hz hx
    simp only [figure, join, place, List.mem_append, List.mem_map] at hz
    rcases hz with hz | ((hw | ⟨p, hs, rfl⟩) | (he | ⟨p, hn, rfl⟩))
    · have := hsmall z hz; omega
    · have := hy _ h.west _ z hw; omega
    · rw [transpose_at, Prod.swap] at hx ⊢
      exact extreme h.south h.north rfl (k.testBit 1) (k.testBit 3) p (.inl hs) hx
    · have := hy _ h.east _ z he; omega
    · rw [transpose_at, Prod.swap] at hx ⊢
      exact extreme h.south h.north rfl (k.testBit 1) (k.testBit 3) p (.inr hn) hx
  · intro hw
    have hv := Band.west h.west (k.testBit 0) rfl hw
    have lift (z) (hz : z ∈ (a.W.mark (k.testBit 0)).holes) : z ∈ (a.figure k cols).holes :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hz))
    exact ⟨lift _ hv.1, lift _ hv.2⟩
  · intro hs
    have hv := Band.west h.south (k.testBit 1) rfl hs
    have lift (z) (hz : z ∈ (a.S.mark (k.testBit 1)).holes) :
        transpose.atSite z ∈ (a.figure k cols).holes :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hz)))
    exact ⟨lift _ hv.1, lift _ hv.2⟩

end Star

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
