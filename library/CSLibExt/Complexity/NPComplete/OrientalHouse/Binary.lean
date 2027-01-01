/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Network

/-!
# Subdividing a signed connection

A wire runs from its first endpoint to its second. Its
ends may independently be signals or constraints. Use an extra signal next
to each constraint end, then alternate binary constraints and signals. Two
binary constraints give equality, three give negation. A longer straight
stretch near the right end accommodates the difference in length. This
also prevents any one signal from meeting two nonbinary constraints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- Kinds of the two endpoints and the required change in truth value. -/
structure Wire where
  left : Bool
  right : Bool
  invert : Bool
  deriving DecidableEq

namespace Wire

variable (w : Wire)

/-- The number of links between successive nodes. -/
def count : ℕ := w.left.toNat + (if w.invert then 6 else 4) + w.right.toNat

/-- Node `j` is a constraint when its distance from the first signal is odd. -/
def gate (j : ℕ) : Bool := decide ((j + w.left.toNat) % 2 = 1)

/-- Offset along the dilated segment in units of tiles. The first and last
nodes are at `0` and `pitch`. -/
def pos (pitch j : ℕ) :=
  if j = 0 then 0 else if j + w.right.toNat < w.count then j + 1 - w.left.toNat
  else pitch - (w.count - j)

/-- Truth value on link `j`, starting with value `b` on link zero. -/
def value (b : Bool) (j : ℕ) : Bool :=
  b ^^ decide (((j + 1 - w.left.toNat) / 2) % 2 = 1)

theorem range : 4 ≤ w.count ∧ w.count ≤ 8 := by
  have h : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have := h w.left
  have := h w.right
  unfold count
  split <;> omega

theorem ends : w.gate 0 = w.left ∧ w.gate w.count = w.right := by
  rcases w with ⟨_ | _, _ | _, _ | _⟩ <;> decide

theorem alternate (j : ℕ) : w.gate (j + 1) = !w.gate j := by
  by_cases h : (j + w.left.toNat) % 2 = 1
  · have hn : (j + 1 + w.left.toNat) % 2 ≠ 1 := by omega
    simp [gate, h, hn]
  · have hp : (j + 1 + w.left.toNat) % 2 = 1 := by omega
    simp [gate, h, hp]

theorem positions {pitch : ℕ} (h : 12 ≤ pitch) :
    w.pos pitch 0 = 0 ∧ w.pos pitch w.count = pitch ∧
      ∀ j, j < w.count → w.pos pitch j < w.pos pitch (j + 1) := by
  rcases w with ⟨_ | _, _ | _, _ | _⟩ <;>
    norm_num [count, pos, Bool.toNat] <;> intro j hj <;> split_ifs <;> omega

theorem initial (b) : w.value b 0 = b := by
  unfold value
  cases w.left <;> cases b <;> rfl

theorem final (b) : w.value b (w.count - 1) = (b ^^ w.invert) := by
  rcases w with ⟨_ | _, _ | _, _ | _⟩ <;> cases b <;> rfl

theorem next (b j) (h : j + 1 < w.count) :
    w.value b (j + 1) = (w.value b j ^^ w.gate (j + 1)) := by
  have ok : ∀ l r i x : Bool, ∀ k : Fin 8,
      let u : Wire := ⟨l, r, i⟩
      u.value x (k.val + 1) = (u.value x k.val ^^ u.gate (k.val + 1)) := by decide +kernel
  have := w.range
  exact ok w.left w.right w.invert b ⟨j, by omega⟩

/-- Local wire equations force the unique assignment determined by the first link. -/
theorem forces (v : ℕ → Bool) (step : ∀ j, j + 1 < w.count →
    v (j + 1) = (v j ^^ w.gate (j + 1))) (j) (hj : j < w.count) :
    v j = w.value (v 0) j := by
  induction j with
  | zero => exact (w.initial _).symm
  | succ j ih => rw [step j hj, ih (by omega), w.next _ j hj]

end Wire

/-- The ports of a signed circuit are two ends of each segment. Rotation
at a node specifies both incidence and clockwise order. -/
structure Signed (E : Type) where
  rot : Equiv.Perm (E × Bool)
  gate : E × Bool → Bool
  inv : E → Bool
  stay (d) : gate (rot d) = gate d
  small (d) : rot d = d ∨ rot (rot d) = d ∨ rot (rot (rot d)) = d
  connected (p : E × Bool → Prop) : (∀ d, p d → p (rot d)) →
    (∀ e b, p (e, b) → p (e, !b)) → ∀ d, p d → ∀ d', p d'

namespace Signed

variable {E : Type} (G : Signed E)

/-- Wire parameters read from the original signed circuit. -/
def wire (e : E) : Wire := ⟨G.gate (e, false), G.gate (e, true), G.inv e⟩

/-- Original edge and link index, then the end in the orientation of the edge. -/
abbrev Port := (Σ e : E, Fin (G.wire e).count) × Bool

/-- Embed either end of an original edge. -/
def terminal (d : E × Bool) : G.Port :=
  let n := (G.wire d.1).count
  (⟨d.1, ⟨if d.2 then n - 1 else 0, by have := (G.wire d.1).range; dsimp [n]; split <;> omega⟩⟩,
    d.2)

/-- The matched end of one link. -/
def mate (d : G.Port) : G.Port := (d.1, !d.2)

/-- Node kind at this end of the link. -/
def kind (d : G.Port) := (G.wire d.1.1).gate (d.1.2.val + d.2.toNat)

/-- Rotation follows the original circuit at terminals and exchanges
the two incident links at every intermediate node. -/
def turn (d : G.Port) : G.Port :=
  let e := d.1.1
  let j := d.1.2.val
  if d.2 then
    if h : j + 1 < (G.wire e).count then (⟨e, ⟨j + 1, h⟩⟩, false)
    else G.terminal (G.rot (e, true))
  else if j = 0 then G.terminal (G.rot (e, false))
  else (⟨e, ⟨j - 1, by have := d.1.2.isLt; dsimp [e, j]; omega⟩⟩, true)

lemma terminal_injective : Function.Injective G.terminal := by
  intro a b h
  exact congrArg (fun d : G.Port => (d.1.1, d.2)) h

lemma at_terminal (d : E × Bool) :
    G.kind (G.terminal d) = G.gate d ∧ G.turn (G.terminal d) = G.terminal (G.rot d) := by
  obtain ⟨e, _ | _⟩ := d
  · exact ⟨(G.wire e).ends.1, rfl⟩
  have := (G.wire e).range
  have eq : (G.wire e).count - 1 + 1 = (G.wire e).count := by omega
  constructor
  · change (G.wire e).gate ((G.wire e).count - 1 + 1) = _
    rw [eq]
    exact (G.wire e).ends.2
  · simp only [turn, terminal, ite_true, eq, lt_self_iff_false, dite_false]

/-- The two ports at an internal node. -/
theorem internal (e : E) (j : ℕ) (h : j + 1 < (G.wire e).count) :
    let x : G.Port := (⟨e, ⟨j, by omega⟩⟩, true)
    let y : G.Port := (⟨e, ⟨j + 1, h⟩⟩, false)
    G.turn x = y ∧ G.turn y = x ∧ G.kind x = G.kind y ∧ x ≠ y := by
  simp [turn, h, kind]

/-- Eliminate a port by considering a terminal or the two ends at a subdivision. -/
theorem cases (p : G.Port → Prop) (endpt : ∀ d, p (G.terminal d))
    (middle : ∀ e j, ∀ h : j + 1 < (G.wire e).count,
      p (⟨e, ⟨j, by omega⟩⟩, true) ∧ p (⟨e, ⟨j + 1, h⟩⟩, false)) : ∀ d, p d := by
  rintro ⟨⟨e, ⟨j, hj⟩⟩, _ | _⟩
  · cases j with
    | zero => exact endpt (e, false)
    | succ j => exact (middle e j hj).2
  · by_cases h : j + 1 < (G.wire e).count
    · exact (middle e j h).1
    have eq : j = (G.wire e).count - 1 := by omega
    subst j
    exact endpt (e, true)

end Signed

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
