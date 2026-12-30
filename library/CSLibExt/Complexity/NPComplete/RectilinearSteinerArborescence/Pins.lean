/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Square

/-!
# Logical readings at the four midpoints

For a valid star the flux of any signal equals its net charge at the active midpoints for any
code. A signal reading the figure of a listed filling sends its output bits. If it also receives
that profile's input bits, it covers the forced sites and attains each piece's fee.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Diagram Logic

/-- West wire midpoint in the receiving gate's frame. -/
def Wmid : Site := (-97, 50)

/-- South wire midpoint in the receiving gate's frame. -/
def Smid : Site := (50, -97)

/-- East wire midpoint in the sending gate's frame. -/
def Emid : Site := (95, -46)

/-- North wire midpoint in the sending gate's frame. -/
def Nmid : Site := (-46, 95)

/-- The signal at the site must equal the port bit whenever the port is present. -/
def ReadsAt (s : Signal) (p : Site) (a : Port) : Prop := ∀ b, a = some b → s p = b

/-- The signal agrees with the active west and south inputs at their midpoints. -/
def Receives (s : Signal) (p : Pins) : Prop := ReadsAt s Wmid p.w ∧ ReadsAt s Smid p.s

/-- The signal agrees with the active east and north outputs at their midpoints. -/
def Sends (s : Signal) (p : Pins) : Prop := ReadsAt s Emid p.e ∧ ReadsAt s Nmid p.n

/-- Charge the integer value of the signal at the site for a present port, and zero for an
absent one. -/
def bill (s : Signal) (z : Site) (p : Port) : ℤ := if p.isSome then (s z).toNat else 0

/-- Sum the west and south midpoint charges and subtract the east and north charges. -/
def net (s : Signal) (p : Pins) : ℤ :=
  bill s Wmid p.w + bill s Smid p.s - bill s Emid p.e - bill s Nmid p.n

namespace Star

variable {a : Star} {k : ℕ} {cols : List ℕ} {s : Signal}

/-- For a valid star, any signal and any code, the flux of the pieces equals the net midpoint
charge for that code's profile. -/
theorem net_eq (h : a.Valid) (s : Signal) (k : ℕ) : flux s a.pieces = net s (a.profile k) := by
  have hh (c : Band) (v : Signal) (z : Site) (b : Bool) :
      bill v z (c.signal b) = if c.live then ((v z).toNat : ℤ) else 0 := by
    cases e : c.live <;> simp [bill, Band.signal, e]
  have hc : flux s [a.center] =
      ((if a.W.live then ((s a.g.w).toNat : ℤ) else 0) +
       (if a.S.live then ((s a.g.s).toNat : ℤ) else 0)) -
      ((if a.E.live then ((s a.g.e).toNat : ℤ) else 0) +
       (if a.N.live then ((s a.g.n).toNat : ℤ) else 0)) := by
    simp only [flux, List.flatMap_singleton, center, Piece.inputs, Piece.outputs, identity_frame,
      List.map_id, Patch.inputs, Patch.outputs, pay_append, Int.natCast_add, W, S, E, N,
      decide_eq_true_eq]
    split_ifs <;> simp [pay, Bool.toNat, Bool.cond_eq_ite]
  rw [pieces, flux_append, flux_append, flux_append, flux_append, hc, Frame.carry_flux,
    Frame.carry_flux, Band.flux_eq h.west, Band.flux_eq h.south, Band.flux_eq h.east,
    Band.flux_eq h.north, net, profile, hh, hh, hh, hh]
  have he : (if a.E.live then ((s a.E.arm.start).toNat : ℤ) - (s a.E.arm.stop).toNat else 0) =
      (if a.E.live then ((s a.g.e).toNat : ℤ) - (s Emid).toNat else 0) := by
    split
    · rename_i h₁; rw [east_inner h h₁]; rfl
    · rfl
  have hn : (if a.N.live then ((s (transpose.atSite a.N.arm.start)).toNat : ℤ) -
      (s (transpose.atSite a.N.arm.stop)).toNat else 0) =
      (if a.N.live then ((s a.g.n).toNat : ℤ) - (s Nmid).toNat else 0) := by
    split
    · rename_i h₁; rw [north_inner h h₁]; rfl
    · rfl
  simp only [Function.comp_apply, he, hn, show a.W.arm.start = Wmid by rfl,
    show a.W.arm.stop = a.g.w by rfl, show transpose.atSite a.S.arm.start = Smid by rfl,
    show transpose.atSite a.S.arm.stop = a.g.s by rw [transpose_at]; rfl]
  split_ifs <;> omega

/-- For a valid star, if the signal gives every piece an allowed code, there exists a listed
central code whose signed profile the signal both receives and sends. -/
theorem decode (h : a.Valid) (ha : Allowed s a.pieces) :
    ∃ k ∈ a.g.codes, Receives s (a.profile k) ∧ Sends s (a.profile k) := by
  simp only [pieces, Allowed, List.forall_mem_append] at ha
  obtain ⟨hc, ⟨⟨hw, hs⟩, he, hn⟩⟩ := ha
  let k := a.g.ports (a.g.active s)
  have hk : k ∈ a.g.codes := by
    have ht := hc _ List.mem_cons_self
    simpa only [Piece.code, Piece.localSet, center, identity_frame, Function.comp_id] using ht
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Patch.bits (s := s)
    (g := a.g) (List.mem_append_left _ h.member)
  refine ⟨k, hk, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v hv
    change a.W.signal (k.testBit 0) = some v at hv
    unfold Band.signal at hv
    split at hv
    · rename_i hl
      have hbit : k.testBit 0 = s a.g.w := h₁.trans (by rw [show decide _ = true from hl]; rfl)
      rw [← Option.some.inj hv, hbit]
      exact Band.allowed h.west hw hl
    · contradiction
  · intro v hv
    change a.S.signal (k.testBit 1) = some v at hv
    unfold Band.signal at hv
    split at hv
    · rename_i hl
      have hbit : k.testBit 1 = s a.g.s := h₂.trans (by rw [show decide _ = true from hl]; rfl)
      rw [← Option.some.inj hv, hbit, ← show transpose.atSite a.S.arm.stop = a.g.s by
        rw [transpose_at]; rfl]
      exact Band.allowed h.south ((transpose.carry_allowed s _).mp hs) hl
    · contradiction
  · intro v hv
    change a.E.signal (k.testBit 2) = some v at hv
    unfold Band.signal at hv
    split at hv
    · rename_i hl
      have hbit : k.testBit 2 = s a.g.e := h₃.trans (by rw [show decide _ = true from hl]; rfl)
      rw [← Option.some.inj hv, hbit, ← east_inner h hl]
      exact Band.allowed h.east he hl
    · contradiction
  · intro v hv
    change a.N.signal (k.testBit 3) = some v at hv
    unfold Band.signal at hv
    split at hv
    · rename_i hl
      have hbit : k.testBit 3 = s a.g.n := h₄.trans (by rw [show decide _ = true from hl]; rfl)
      rw [← Option.some.inj hv, hbit, ← north_inner h hl]
      exact Band.allowed h.north ((transpose.carry_allowed s _).mp hn) hl
    · contradiction

/-- For a valid star and a listed filling, a signal reading its figure sends the corresponding
outputs. If the signal receives the inputs as well, it fills all the pieces. -/
theorem realize (h : a.Valid) (hk : (k, cols) ∈ a.g.fills)
    (hr : Reads s (a.figure k cols)) :
    Sends s (a.profile k) ∧ (Receives s (a.profile k) → Filled s a.pieces) := by
  have hw := (Band.extend h.west (k.testBit 0)).included
  have hs := List.map_subset transpose.atSite (Band.extend h.south (k.testBit 1)).included
  have he := (Band.extend h.east (k.testBit 2)).included
  have hn := List.map_subset transpose.atSite (Band.extend h.north (k.testBit 3)).included
  have nd := (border h hk).closed.1
  obtain ⟨rc, rr⟩ := read_join hr nd (List.filter_subset_self _)
    (join_included (join_included hw hs) (join_included he hn))
  have nd' := (List.nodup_append.mp nd).2.1
  obtain ⟨rin, rout⟩ := read_join rr nd' (join_included hw hs) (join_included he hn)
  obtain ⟨rw', rs'⟩ := read_join rin (List.nodup_append.mp nd').1 hw hs
  obtain ⟨re, rn'⟩ := read_join rout (List.nodup_append.mp nd').2.1 he hn
  have rs := read_place transpose.inj rs'
  have rn := read_place transpose.inj rn'
  refine ⟨⟨?_, ?_⟩, fun hi => ?_⟩
  · intro v hv
    change a.E.signal (k.testBit 2) = some v at hv
    unfold Band.signal at hv
    split at hv
    · rw [← Option.some.inj hv]
      exact Band.output h.east _ re rfl (by assumption)
    · contradiction
  · intro v hv
    change a.N.signal (k.testBit 3) = some v at hv
    unfold Band.signal at hv
    split at hv
    · rw [← Option.some.inj hv]
      exact Band.output h.north _ rn rfl (by assumption)
    · contradiction
  obtain ⟨hwf, hwv⟩ := Band.realize h.west _ rw' fun hl =>
    hi.1 _ (show a.W.signal (k.testBit 0) = _ by rw [Band.signal, ite_eq_left hl]; rfl)
  obtain ⟨hsf, hsv⟩ := Band.realize h.south _ rs fun hl =>
    hi.2 _ (show a.S.signal (k.testBit 1) = _ by rw [Band.signal, ite_eq_left hl]; rfl)
  have hg : a.g.Basic := List.mem_append_left _ h.member
  have hwest (ht : a.g.west < a.g.height) : s a.g.w = k.testBit 0 := by
    have hu := hwv (decide_eq_true ht)
    change s a.g.w = (k.testBit 0 ^^ a.W.arm.sign ^^ a.W.arm.sign) at hu
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hu
  have hsouth (ht : a.g.south < a.g.width) : s a.g.s = k.testBit 1 := by
    have hu := hsv (decide_eq_true ht)
    rw [Function.comp_apply, transpose_at] at hu
    change s a.g.s = (k.testBit 1 ^^ a.S.arm.sign ^^ a.S.arm.sign) at hu
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hu
  obtain ⟨hc, hcost, hp⟩ := Patch.filled hg hk rc hwest hsouth
  obtain ⟨_, _, h₁, h₂⟩ := Patch.bits (s := s) hg
  rw [hp] at h₁ h₂
  have hef := Band.realize h.east _ re fun hl => by
    rw [east_inner h hl]
    change s a.g.e = k.testBit 2
    exact (h₁.trans (by rw [show decide _ = true from hl]; rfl)).symm
  have hnf := Band.realize h.north _ rn fun hl => by
    rw [Function.comp_apply, north_inner h hl]
    change s a.g.n = k.testBit 3
    exact (h₂.trans (by rw [show decide _ = true from hl]; rfl)).symm
  simp only [pieces, Filled, List.forall_mem_append]
  refine ⟨?_, ⟨⟨hwf, (transpose.carry_filled s _).mpr hsf⟩, hef.1,
    (transpose.carry_filled s _).mpr hnf.1⟩⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  simpa only [Piece.forced, Piece.fee, Piece.charge, Piece.localSet, center, identity_frame,
    Function.comp_id, List.map_id] using And.intro hc hcost

end Star

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
