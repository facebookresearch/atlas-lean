/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Pins

/-!
# The local implementation of the signed gate alphabet

The logical alphabet permits a transposed square and arbitrary changes of polarity.
The four low bits of the sign mask matter. An index outside the square table is an
empty cell with no active ports.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Diagram Logic

private def rotate (p : Pins) : Pins := ⟨p.s, p.w, p.n, p.e⟩

/-- A port profile with all four connections absent. -/
def silent : Pins := ⟨none, none, none, none⟩

/-- The pieces are legal and their flux agrees with each listed profile's net charge. Every
signal giving allowed codes receives and sends some listed profile. Each listed profile admits a
footprint on precisely the pieces' cells satisfying its border conditions. Any signal reading
that footprint sends the outputs and, if it receives the inputs, fills all pieces. -/
structure Implements (L : List Piece) (Q : List Pins) : Prop where
  legal : Legal L
  price : ∀ s, ∀ p ∈ Q, flux s L = net s p
  lower : ∀ s, Allowed s L → ∃ p ∈ Q, Receives s p ∧ Sends s p
  upper : ∀ p ∈ Q, ∃ F : Footprint, F.sites = L.flatMap Piece.cells ∧ Border F p ∧
    ∀ s, Reads s F → Sends s p ∧ (Receives s p → Filled s L)

private theorem border_swap {F : Footprint} {p : Pins} (h : Border F p) :
    Border (F.place transpose.atSite) (rotate p) := by
  refine ⟨?_, List.map_subset transpose.atSite h.holes, transpose.place_sound h.closed,
    ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rw [transpose_at]
    exact region_swap (h.contains x hx)
  · intro z hz he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rw [transpose_at] at he ⊢
    exact h.north x hx he
  · intro z hz he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rw [transpose_at] at he ⊢
    exact h.east x hx he
  · intro hs
    have hv := h.south hs
    exact ⟨List.mem_map_of_mem (f := transpose.atSite) hv.1,
      List.mem_map_of_mem (f := transpose.atSite) hv.2⟩
  · intro hw
    have hv := h.west hw
    exact ⟨List.mem_map_of_mem (f := transpose.atSite) hv.1,
      List.mem_map_of_mem (f := transpose.atSite) hv.2⟩

private theorem implements_swap {L : List Piece} {Q : List Pins} (h : Implements L Q) :
    Implements (L.map transpose.carry) (Q.map rotate) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Legal, List.forall_mem_map]
    exact h.legal
  · intro s p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [Frame.carry_flux, h.price _ q hq, net, net, rotate]
    have h₁ (r) : bill (s ∘ transpose.atSite) Wmid r = bill s Smid r := rfl
    have h₂ (r) : bill (s ∘ transpose.atSite) Smid r = bill s Wmid r := rfl
    have h₃ (r) : bill (s ∘ transpose.atSite) Emid r = bill s Nmid r := rfl
    have h₄ (r) : bill (s ∘ transpose.atSite) Nmid r = bill s Emid r := rfl
    simp only [h₁, h₂, h₃, h₄]
    omega
  · intro s ha
    obtain ⟨q, hq, hi, ho⟩ := h.lower _ ((transpose.carry_allowed s L).mp ha)
    exact ⟨rotate q, List.mem_map_of_mem hq, ⟨hi.2, hi.1⟩, ho.2, ho.1⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨F, hs, hb, hu⟩ := h.upper q hq
    refine ⟨F.place transpose.atSite, ?_, border_swap hb, fun s hr => ?_⟩
    · rw [Frame.carry_sites, ← hs]; rfl
    · obtain ⟨ho, hi⟩ := hu _ (read_place transpose.inj hr)
      exact ⟨⟨ho.2, ho.1⟩, fun hv => (transpose.carry_filled s L).mpr (hi ⟨hv.2, hv.1⟩)⟩

private theorem implements_star {a : Star} (h : a.Valid) :
    Implements a.pieces (a.g.codes.map a.profile) := by
  refine ⟨Star.legal h, ?_, ?_, ?_⟩
  · intro s p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact Star.net_eq h _ _
  · intro s hs
    obtain ⟨k, hk, he⟩ := Star.decode h hs
    exact ⟨_, List.mem_map_of_mem hk, he⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨k, cols⟩, hc, rfl⟩ := List.mem_map.mp hk
    exact ⟨a.figure k cols, a.sites _ _, Star.border h hc, fun _ hr => Star.realize h hc hr⟩

private theorem implements_empty : Implements [] [silent] := by
  have hr (s : Signal) : Receives s silent ∧ Sends s silent := by
    simp [Receives, Sends, ReadsAt, silent]
  refine ⟨by simp [Legal], ?_, fun s _ => ⟨_, List.mem_cons_self, hr s⟩, ?_⟩
  · intro s p hp
    obtain rfl := List.mem_singleton.mp hp
    rfl
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨⟨[], []⟩, rfl, ?_, fun s _ => ⟨(hr s).2, fun _ => by simp [Filled]⟩⟩
    exact ⟨by simp, fun _ h => h, ⟨List.nodup_nil, fun _ h => by contradiction⟩,
      by simp, by simp, by simp [silent], by simp [silent]⟩

/-- Take the indexed star's pieces with the indicated signs and optional transposition, or no
pieces for an index outside the table. -/
def body (t : Gate) : List Piece :=
  match Patch.squares[t.1]? with
  | none => []
  | some g =>
    let a : Star := ⟨g, t.2.1, t.2.2⟩
    if t.2.1 then a.pieces.map transpose.carry else a.pieces

private theorem implements (t : Gate) : Implements (body t) (choices t) := by
  obtain ⟨i, b, m⟩ := t
  rw [body, choices]
  dsimp only
  cases h : Patch.squares[i]? with
  | none => exact implements_empty
  | some g =>
    have hc := implements_star (a := ⟨g, b, m⟩) (Star.valid (List.mem_of_getElem? h))
    cases b
    · exact hc
    · have hr := implements_swap hc
      rw [List.map_map] at hr
      exact hr

/-- Cap the square index at eight, retain the transposition flag and keep the low four sign
bits. -/
def normGate (t : Gate) : Gate := (min t.1 8, t.2.1, t.2.2 % 16)

/-- Normalizing the gate preserves the entire list of allowed port profiles. -/
theorem choices_norm (t : Gate) : choices (normGate t) = choices t := by
  have hi : Patch.squares[min t.1 8]? = Patch.squares[t.1]? := by
    rcases le_total t.1 8 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none (l := Patch.squares) (i := t.1) h]
      rfl
  have hv (g : Patch) (b : Bool) (k : ℕ) : pins g b (t.2.2 % 16) k = pins g b t.2.2 k := by
    have he (i : ℕ) (hi : i < 4) : (t.2.2 % 16).testBit i = t.2.2.testBit i := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hi,
        Bool.true_and]
    cases b <;> simp only [pins, he 0 (by decide), he 1 (by decide), he 2 (by decide),
      he 3 (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [choices, normGate, hi]
  cases Patch.squares[t.1]? with
  | none => rfl
  | some g => exact List.map_congr_left fun k _ => hv g _ k

/-- The piece list of the normalized gate. -/
def unitPlan (t : Gate) := body (normGate t)

/-- For every gate, the normalized plan is legal and its flux equals each listed profile's net
charge for any signal. Every signal with allowed codes receives and sends some listed profile.
For each profile there is a border footprint on the plan's cells such that any signal reading it
sends the outputs and fills all pieces if it receives the inputs. -/
theorem unit_spec (t : Gate) : Implements (unitPlan t) (choices t) := by
  rw [← choices_norm t]
  exact implements (normGate t)

private theorem inhabited (t : Gate) : (choices t) ≠ [] := by
  rw [choices]
  cases h : Patch.squares[t.1]? with
  | none => exact List.cons_ne_nil _ _
  | some g =>
    have hg := List.mem_of_getElem? h
    have he : g.codes ≠ [] := by
      simp only [Patch.squares, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact fun hn => he (List.map_eq_nil_iff.mp hn)

/-- The first allowed profile, with the all-absent profile as the list lookup default. -/
def ports (t : Gate) := (choices t).headD silent

/-- The default port profile of every gate belongs to its list of choices. -/
theorem ports_mem (t : Gate) : ports t ∈ choices t := by
  rw [ports]
  have h := inhabited t
  cases he : choices t with
  | nil => exact (h he).elim
  | cons => exact List.mem_cons_self

/-- Two profiles have identical port activity on all four sides. -/
def Same (p q : Pins) : Prop := p.w.isSome = q.w.isSome ∧ p.s.isSome = q.s.isSome ∧
  p.e.isSome = q.e.isSome ∧ p.n.isSome = q.n.isSome

/-- Any profile among a gate's choices agrees with its default profile on which ports are
active. -/
theorem same {t : Gate} {p : Pins} (h : p ∈ choices t) : Same p (ports t) := by
  have h' := ports_mem t
  generalize ports t = q at h' ⊢
  rw [choices] at h h'
  generalize Patch.squares[t.1]? = r at h h'
  cases r <;> simp only [List.mem_singleton, List.mem_map] at h h'
  · subst p q; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨k, _, rfl⟩ := h
    obtain ⟨j, _, rfl⟩ := h'
    have hm (a b : Bool) (v : Bool) :
        (if v then some a else none).isSome = (if v then some b else none).isSome := by
      cases v <;> rfl
    cases t.2.1 <;> exact ⟨hm _ _ _, hm _ _ _, hm _ _ _, hm _ _ _⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
