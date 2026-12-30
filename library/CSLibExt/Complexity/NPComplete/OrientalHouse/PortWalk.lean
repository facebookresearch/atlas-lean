/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Canvas
import Mathlib.Tactic.FinCases

/-!
# First returns through the links of a switch network

The walk crosses a seam before taking the next turn. It follows an outgoing
track to the gate and the next track back, while a private circle stays at
the signal. Each link is ranked by the remaining distance to its gate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Net Block

namespace PortWalk

open Track

variable {A : Type} [Finite A] [DecidableEq A] (N : Net A) (len : A → ℕ) (live : ∀ a, 0 < len a)

/-- A stop is a switch mark, a core outlet, the opposite mouth or one side of a unit seam. -/
inductive Port (len : A → ℕ) where
  | mark (j : A × Track)
  | outlet (j : A × Track)
  | mouth (j : A × Track)
  | jack (a : A) (k : Fin 5) (i : Fin (len a)) (gateward : Bool)

/-- Offsets -20,-8,0,8,20 in the gate frame, reversed in the signal frame. -/
def track : Fin 5 → Track := ![west, left, center, right, east]

/-- Dummy, before and after belong to the private three-contact circle. -/
def lane : Track → Option (Fin 5)
  | west => some 0 | left => some 1 | center => some 2 | right => some 3 | east => some 4
  | _ => none

/-- Across a unit seam, the signal-side jack is false and the gate-side jack is true. -/
def mate : Port len → Port len
  | .mark j => .mark j | .outlet j => .mouth j | .mouth j => .outlet j
  | .jack a k i b => .jack a k i (!b)

/-- Closed-fragment successor, including the reversal of offsets on a physical wire. -/
def turn : Port len → Port len
  | .mark j => .outlet j
  | .outlet j => .mark j
  | .mouth j => match lane j.2 with
    | some k => .jack j.1 k ⟨0, live _⟩ false
    | none => .mouth (N.circles j)
  | .jack a k i false => if h : i.val = 0 then .mouth (a, track k)
    else .jack a k ⟨i.val - 1, by omega⟩ true
  | .jack a k i true => if h : i.val + 1 < len a then .jack a k ⟨i.val + 1, h⟩ false else
    let j := N.circles (a, track k)
    .jack j.1 ((lane j.2).getD 0) ⟨len j.1 - 1, by have := live j.1; omega⟩ true

/-- First returns of the compressed walk and a rank certificate for joining its fragments. -/
theorem order :
    let f := turn N len live
    let t := mate len
    let tag : A × Track → Port len := Port.mark
    (∀ k, ∃ j, Orbit.ToMark (f ∘ t) tag j k) ∧
    (∀ j, Orbit.ToMark (f ∘ t) tag (N.circles j) ((f ∘ t) (tag j))) ∧
    ∃ (level : Port len → ℕ) (parent : Port len → Option (Port len)) (cap : ℕ),
      ∀ k, level k < cap ∧ level (f k) = level k ∧ parent (f k) = parent k ∧
        (t k ≠ k → level (t k) ≠ level k) ∧ (level (t k) < level k → parent k = some k) := by
  intro f t tag
  have mouth (j) : Orbit.ToMark (f ∘ t) tag j (.mouth j) := .step (by simp [tag]) .here
  -- On the return track the seam number decreases until we reach the mouth.
  have back (a : A) (k : Fin 5) (n : ℕ) (hn : n < len a) :
      Orbit.ToMark (f ∘ t) tag (a, track k) (.jack a k ⟨n, hn⟩ true) := by
    induction n with
    | zero => exact .step (by simp [tag]) (mouth _)
    | succ n ih =>
      refine .step (by simp [tag]) ?_
      simpa [f, t, mate, turn] using ih (by omega)
  -- The gate never sends a physical track to the private circle.
  have next (a : A) (k : Fin 5) :
      let j := N.circles (a, track k)
      track ((lane j.2).getD 0) = j.2 := by
    fin_cases k <;> by_cases h : N.gate a = a <;> simp [track, circles, h, lane]
  have forth (a : A) (k : Fin 5) (n : ℕ) (hn : n < len a) :
      Orbit.ToMark (f ∘ t) tag (N.circles (a, track k)) (.jack a k ⟨n, hn⟩ false) := by
    have le : n ≤ len a - 1 := by omega
    induction le using Nat.decreasingInduction with
    | self =>
      refine .step (by simp [tag]) ?_
      let j := N.circles (a, track k)
      have h := back j.1 ((lane j.2).getD 0) (len j.1 - 1) (by have := live j.1; omega)
      rw [show track ((lane j.2).getD 0) = j.2 from next a k] at h
      simpa [f, t, mate, turn, show ¬len a - 1 + 1 < len a by omega, j] using h
    | of_succ n hi ih =>
      refine .step (by simp [tag]) ?_
      have h : n + 1 < len a := by omega
      simpa [f, t, mate, turn, h] using ih h
  have out (j : A × Track) : Orbit.ToMark (f ∘ t) tag (N.circles j) (.outlet j) := by
    refine .step (by simp [tag]) ?_
    change Orbit.ToMark _ _ _ (turn N len live (.mouth j))
    rw [turn]
    cases e : lane j.2 with
    | none => exact mouth _
    | some k =>
      have eq : track k = j.2 := by
        obtain ⟨a, d⟩ := j
        cases d <;> simp [lane] at e <;> subst k <;> rfl
      simpa only [eq] using forth j.1 k 0 (live _)
  refine ⟨?_, out, ?_⟩
  · rintro (j | j | j | ⟨a, k, ⟨n, hn⟩, b⟩)
    · exact ⟨j, .here⟩
    · exact ⟨_, out j⟩
    · exact ⟨_, mouth j⟩
    · cases b
      · exact ⟨_, forth a k n hn⟩
      · exact ⟨_, back a k n hn⟩
  -- A fragment points down through its outlet or its signal-side jack.
  -- Gate fragments and private circles have no lower neighbor.
  let level : Port len → ℕ
    | .mark j | .outlet j => len j.1 + 1
    | .mouth j => len j.1
    | .jack a _ i false => len a - i.val
    | .jack a _ i true => len a - (i.val + 1)
  let parent : Port len → Option (Port len)
    | .mark j | .outlet j => some (.outlet j)
    | .mouth j => (lane j.2).map fun k => .jack j.1 k ⟨0, live _⟩ false
    | .jack a k i false => some (.jack a k i false)
    | .jack a k i true => if h : i.val + 1 < len a then
        some (.jack a k ⟨i.val + 1, h⟩ false) else none
  obtain ⟨m, hm⟩ := (Set.finite_range len).bddAbove
  have bound (a) : len a ≤ m := hm (Set.mem_range_self a)
  refine ⟨level, parent, m + 2, ?_⟩
  intro x
  cases x with
  | mark j | outlet j =>
    have := bound j.1
    simp [level, parent, f, t, turn, mate]
    omega
  | mouth j =>
    obtain ⟨a, d⟩ := j
    have := bound a
    cases d <;> simp [level, parent, f, t, turn, mate, lane, circles] <;> omega
  | jack a k i b =>
    have := bound a
    cases b
    · have inverse : ∀ l, lane (track l) = some l := by decide
      rcases i with ⟨_ | n, hi⟩
      · simp [level, parent, f, t, turn, mate, inverse]
        omega
      · simp [level, parent, f, t, turn, mate, hi]
        omega
    · have last (c : A) : len c - 1 + 1 = len c := by have := live c; omega
      by_cases h : i.val + 1 < len a <;>
        simp [level, parent, f, t, turn, mate, h, last] <;> omega

end PortWalk

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
