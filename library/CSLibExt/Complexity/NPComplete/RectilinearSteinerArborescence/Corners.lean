/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Geometry

/-!
# Half-wires with fixed boundary sites

A horizontal arm starts or ends at the shared wire midpoint, represented by `(95, -46)` in the
source frame and `(-97, 50)` in the destination frame. For arm indices one through three, the
path satisfies the wire restrictions and reaches the specified stop with the initial bit toggled
according to the arm's sign.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Diagram

/-- For an incoming arm `i` is the port offset. For an outgoing arm the square width
is `i + 2` and the offset of the east port is one. -/
structure Arm where
  inward : Bool
  i : ℕ
  sign : Bool

namespace Arm

/-- The west midpoint for an inward arm, or the square's east port position for an outward arm. -/
def start (a : Arm) : Site := if a.inward then (-97, 50) else ((a.i : ℤ) + 1, 1)

/-- The square's west port position for an inward arm, or the east midpoint for an outward arm. -/
def stop (a : Arm) : Site := if a.inward then (-1, a.i) else (95, -46)

/-- Assemble the arm from straight runs, correction steps and a choice of two or three moves for
the required parity. -/
def path (a : Arm) : List Move :=
  let x := if a.inward then 96 else 94 - a.i
  let y := if a.inward then 50 - a.i else 47
  let δ := (x : ℤ) - 2 * (y : ℤ) + 3
  let k := y - 3 - δ.natAbs
  List.replicate (k / 2) (2, 1) ++
    List.replicate δ.natAbs (if δ < 0 then (1, 1) else (3, 1)) ++
    (if a.sign = y.testBit 0 then [(1, 1), (1, 1), (1, 1)] else [(2, 2), (1, 1)]) ++
    List.replicate (k - k / 2) (2, 1)

/-- Use the signed bit as the initial phase for an inward arm and the given bit for an outward
arm. -/
def source (a : Arm) (b : Bool) : Bool := if a.inward then b ^^ a.sign else b

/-- The step patches along the arm, beginning at its start site. -/
def pieces (a : Arm) := wire a.start a.path

/-- The arm's wire filling initialized with the source phase for the given bit. -/
def footprint (a : Arm) (b : Bool) := fill a.start a.path (a.source b)

/-- The six-step ray at the square end of the arm, oriented by the direction of travel. -/
def tip (a : Arm) (b : Bool) :=
  if a.inward then ray (a.i + 1) a.i true false b else ray (a.i + 2) 1 false false b

/-- The arm index is one, two or three. -/
def Valid (a : Arm) := a.i = 1 ∨ a.i = 2 ∨ a.i = 3

private def followsB : List Move → Bool
  | [] => true
  | m :: ms => Moves.contains m && (m.2 != 2 || ms.head? == some (1, 1)) && followsB ms

private theorem follows_ok (ms : List Move) (h : followsB ms = true) : Follows ms := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    simp only [followsB, Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true,
      bne_iff_ne, beq_iff_eq] at h
    exact ⟨h.1.1, fun he => h.1.2.resolve_left (not_not.mpr he), ih h.2⟩

variable {a : Arm}

/-- For a valid arm, the path uses only the permitted moves and follows each double drop by `(1,
1)`. -/
theorem follows (h : a.Valid) : Follows a.path := by
  apply follows_ok
  obtain ⟨d, i, s⟩ := a
  change i = 1 ∨ i = 2 ∨ i = 3 at h
  rcases h with rfl | rfl | rfl <;> cases d <;> cases s <;> decide +kernel

/-- For a valid arm and either starting bit, the path ends at the arm's stop with that bit
toggled exactly when the sign is set. -/
theorem endpoint (h : a.Valid) (b : Bool) : finish a.start a.path b = (a.stop, b ^^ a.sign) := by
  obtain ⟨d, i, s⟩ := a
  change i = 1 ∨ i = 2 ∨ i = 3 at h
  rcases h with rfl | rfl | rfl <;> cases d <;> cases s <;> cases b
  all_goals as_aux_lemma => decide +kernel

/-- The arm stays in its prescribed part of the gate region. The tip contains its sites and
holes for `|x| ≤ 12`, and every tip hole belongs to the full arm. Holes at `x = 95` require a
false outgoing signal and lie at heights `-46` or `-47`. A false incoming signal requires holes
at `(-96, 49)` and `(-96, 50)`. -/
structure Shape (a : Arm) (b : Bool) : Prop where
  bounds : ∀ z ∈ (a.footprint b).sites, region z ∧ (z.1 + 2 * z.2).natAbs ≤ 10 ∧
    z.2.natAbs ≤ 60 ∧ (if a.inward then z.1 < 0 else (a.i : ℤ) + 2 ≤ z.1) ∧
    (z.1.natAbs ≤ 12 → z ∈ (a.tip b).sites)
  near : ∀ z ∈ (a.footprint b).holes, z.1.natAbs ≤ 12 → z ∈ (a.tip b).holes
  sub : (a.tip b).holes ⊆ (a.footprint b).holes
  east : ∀ z ∈ (a.footprint b).holes, z.1 = 95 →
    a.inward = false ∧ (b ^^ a.sign) = false ∧ (z.2 = -46 ∨ z.2 = -47)
  west : a.inward = true → (b ^^ a.sign) = false →
    (-96, 49) ∈ (a.footprint b).holes ∧ (-96, 50) ∈ (a.footprint b).holes

private def check (a : Arm) (b : Bool) : Bool :=
  let f := a.footprint b
  let t := a.tip b
  (f.sites.all fun z =>
    decide ((-96 ≤ z.1 ∧ z.1 ≤ 95) ∧ (-96 ≤ z.2 ∧ z.2 ≤ 95) ∧
      (2 * z.1 + z.2).natAbs ≤ 145 ∧ (z.1 + 2 * z.2).natAbs ≤ 10 ∧ z.2.natAbs ≤ 60 ∧
      (if a.inward then z.1 < 0 else (a.i : ℤ) + 2 ≤ z.1)) &&
      (decide (12 < z.1.natAbs) || t.sites.contains z)) &&
  (f.holes.all fun z => (decide (12 < z.1.natAbs) || t.holes.contains z) &&
      decide (z.1 = 95 → a.inward = false ∧ (b ^^ a.sign) = false ∧ (z.2 = -46 ∨ z.2 = -47))) &&
  (t.holes.all f.holes.contains) &&
  decide (a.inward = true → (b ^^ a.sign) = false →
    (-96, 49) ∈ f.holes ∧ (-96, 50) ∈ f.holes)

private theorem check_sound (b : Bool) (h : a.check b = true) : a.Shape b := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨?_, ?_, fun _ hm => h₃ _ hm, fun z hz => (h₂ z hz).2, h₄⟩
  · intro z hz
    obtain ⟨⟨hx, hy, ha, hb, hc, hd⟩, he⟩ := h₁ z hz
    exact ⟨⟨hx, hy, ha, by omega, .inr (by omega)⟩, hb, hc, hd,
      fun hle => he.resolve_left (not_lt_of_ge hle)⟩
  · exact fun z hz hle => (h₂ z hz).1.resolve_left (not_lt_of_ge hle)

set_option maxHeartbeats 3500000 in
-- Each of the twenty-four kernel checks reads the full run, including the central collar.
set_option maxRecDepth 4096 in
/-- For a valid arm and either bit, the full footprint satisfies the region, tip and boundary
conditions of `Arm.Shape`. -/
theorem shape (h : a.Valid) (b : Bool) : a.Shape b := by
  apply check_sound
  obtain ⟨d, i, s⟩ := a
  change i = 1 ∨ i = 2 ∨ i = 3 at h
  rcases h with rfl | rfl | rfl <;> cases d <;> cases s <;> cases b
  all_goals as_aux_lemma => decide +kernel

end Arm

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
