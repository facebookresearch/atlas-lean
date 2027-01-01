/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Stations
import Mathlib.Tactic.FinCases

/-!
# The global slot equivalence

Use one main switch at every signal site and two auxiliary switches
per arm. A main slot is found by division by four. The only auxiliary
slot indexed by a different arm is the east track, in the preceding gap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Net

open Track

variable {A T : Type} (N : Net A) (n : T → ℕ) (idx : (Σ t, Fin (n t)) ≃ A)

/-- Main switches are indexed by sites and the others by arm and half-gap. -/
abbrev Bank (T A : Type) := T ⊕ A × Bool

/-- Width of a switch, in blocks. -/
def span : Bank T A → ℕ
  | .inl t => 2 * n t
  | .inr _ => 1

/-- Read the track occupying a given slot. -/
def slots : (Σ h : Bank T A, Fin (2 * span n h)) → A × Track
  | ⟨.inl t, k⟩ => mainSlot (fun j => idx ⟨t, j⟩) k
  | ⟨.inr (a, b), k⟩ => N.gapSlot a b k

/-- Address of one of the four main slots belonging to an arm. -/
def mainKey (a : A) (b : Fin 4) : Σ h : Bank T A, Fin (2 * span n h) :=
  let t := idx.symm a
  ⟨.inl t.1, ⟨4 * t.2.val + b.val, by change _ < 2 * (2 * n t.1); omega⟩⟩

/-- Switch and slot of a named track. -/
def key : A × Track → Σ h : Bank T A, Fin (2 * span n h)
  | (a, right) => mainKey n idx a 0
  | (a, center) => mainKey n idx a 1
  | (a, left) => mainKey n idx a 2
  | (a, dummy) => mainKey n idx a 3
  | (a, west) => ⟨.inr (a, false), (0 : Fin 2)⟩
  | (a, before) => ⟨.inr (a, false), (1 : Fin 2)⟩
  | (a, after) => ⟨.inr (a, true), (0 : Fin 2)⟩
  | (a, east) => ⟨.inr (N.sig.symm a, true), (1 : Fin 2)⟩

theorem key_slots (x) : N.key n idx (N.slots n idx x) = x := by
  rcases x with ⟨t | ⟨a, b⟩, k⟩
  · change Fin (2 * (2 * n t)) at k
    let i : Fin (n t) := ⟨k.val / 4, by omega⟩
    let j : Fin 4 := ⟨k.val % 4, by omega⟩
    have eq : k = ⟨4 * i.val + j.val, by omega⟩ := Fin.ext (by dsimp [i, j]; omega)
    change N.key n idx (mainSlot (fun u => idx ⟨t, u⟩) k) = _
    have main (a : A) (r : Fin 4) :
        N.key n idx (a, ![right, center, left, dummy] r) = mainKey n idx a r := by
      fin_cases r <;> rfl
    rw [eq, mainSlot_at, main]
    let pack (s : Σ t, Fin (n t)) : Σ h : Bank T A, Fin (2 * span n h) :=
      ⟨.inl s.1, ⟨4 * s.2.val + j.val, by change _ < 2 * (2 * n s.1); omega⟩⟩
    exact congrArg pack (idx.symm_apply_apply ⟨t, i⟩)
  change Fin 2 at k
  cases b <;> fin_cases k <;> try rfl
  exact congrArg (fun y : A => (⟨.inr (y, true), (1 : Fin 2)⟩ : Σ h : Bank T A,
    Fin (2 * span n h))) (N.sig.symm_apply_apply a)

theorem slots_key (x) : N.slots n idx (N.key n idx x) = x := by
  have main (a : A) (b : Fin 4) :
      N.slots n idx (mainKey n idx a b) = (a, ![right, center, left, dummy] b) := by
    have h := mainSlot_at (fun i => idx ⟨(idx.symm a).1, i⟩) (idx.symm a).2 b
    exact h.trans (Prod.ext (idx.apply_symm_apply a) rfl)
  rcases x with ⟨a, b⟩
  cases b <;> rw [key] <;> first | exact main a _ | rfl | simp [slots, gapSlot]

/-- The slot order on the whole board. -/
def numbering : (Σ h : Bank T A, Fin (2 * span n h)) ≃ A × Track :=
  ⟨N.slots n idx, N.key n idx, N.key_slots n idx, N.slots_key n idx⟩

theorem numbering_next (cycle : ∀ t j, idx ⟨t, finRotate _ j⟩ = N.sig (idx ⟨t, j⟩))
    (h : Bank T A) (j : Fin (2 * span n h)) :
    N.numbering n idx ⟨h, finRotate _ j⟩ = N.advance (N.numbering n idx ⟨h, j⟩) := by
  rcases h with t | ⟨a, b⟩
  · exact N.mainSlot_next (arms := fun k => idx ⟨t, k⟩) (cycle t) j
  · exact N.gapSlot_next a b j

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Net
