/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.TapRows
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.OccurrenceRank

/-!
# A twelve-row gate

Use four three-row taps in order. Columns `c` and `c + 1`
route their four central outputs to a junction in row four.
Vertical indices refer to the bottom of a cell, horizontal
indices to its left boundary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

/-- Select the literal of the three-row group containing `r` in a
gate, using the last slot for all indices at least nine. -/
def activeSlot (g : Gate) (r : ℕ) : Lit :=
  if r < 3 then g.1 else if r < 6 then g.2.1 else if r < 9 then g.2.2.1 else g.2.2.2

/-- Vertical gate weights, including the two columns of the junction. -/
def gateWV (c x r : ℕ) : ℕ :=
  if x < c then 1 else
  if (x = c ∧ 2 ≤ r ∧ r ≤ 7) ∨ (x = c + 1 ∧ 5 ≤ r ∧ r ≤ 10) then 2 else 0

/-- Horizontal gate weights, including the return from the fourth slot. -/
def gateWH (c : ℕ) (g : Gate) (x r : ℕ) : ℕ :=
  if x ≤ c then tapWeight (activeSlot g r) x (r % 3)
  else if x = c + 1 ∧ (r = 4 ∨ r = 10) then 2 else 0

/-- Vertical flows determined by the tap signs and the three vertical
legs leading to the junction. -/
def gateV (c : ℕ) (g : Gate) (a : ℕ → Bool) (x r : ℕ) : ℤ :=
  if x < c then tapV a (activeSlot g r) x (r % 3)
  else if x = c ∧ 2 ≤ r ∧ r ≤ 4 then 2 * signal a g.1
  else if x = c ∧ 5 ≤ r ∧ r ≤ 7 then -2 * signal a g.2.2.1
  else if x = c + 1 ∧ 5 ≤ r ∧ r ≤ 10 then -2 * signal a g.2.2.2 else 0

/-- Horizontal flows for the taps and for the return from the fourth slot. -/
def gateH (c : ℕ) (g : Gate) (a : ℕ → Bool) (x r : ℕ) : ℤ :=
  if x ≤ c then tapH a (activeSlot g r) x (r % 3)
  else if x = c + 1 ∧ r = 10 then 2 * signal a g.2.2.2
  else if x = c + 1 ∧ r = 4 then -2 * signal a g.2.2.2 else 0

/-- All column names of the gate are strictly below the given count. -/
def FitsGate (c : ℕ) (g : Gate) := ∀ j ∈ names g, j < c

variable {c x r : ℕ} {g : Gate}

/-- Both gate weights are at most two. -/
theorem gate_small (c : ℕ) (g : Gate) (x r : ℕ) : gateWV c x r ≤ 2 ∧ gateWH c g x r ≤ 2 := by
  unfold gateWV gateWH tapWeight
  constructor <;> split_ifs <;> decide

/-- The magnitude of each proposed gate flow equals the corresponding weight. -/
theorem gate_sizes (c : ℕ) (g : Gate) (a : ℕ → Bool) (x r : ℕ) :
    (gateV c g a x r).natAbs = gateWV c x r ∧ (gateH c g a x r).natAbs = gateWH c g x r := by
  have h₁ := signal_unit a g.1
  have h₃ := signal_unit a g.2.2.1
  have h₄ := signal_unit a g.2.2.2
  constructor
  · by_cases h : x < c
    · simpa only [gateV, gateWV, ite_eq_left h] using (tap_sizes a (activeSlot g r) x (r % 3)).1
    unfold gateV gateWV
    split_ifs <;> omega
  · by_cases h : x ≤ c
    · simpa only [gateH, gateWH, ite_eq_left h] using (tap_sizes a (activeSlot g r) x (r % 3)).2
    unfold gateH gateWH
    split_ifs <;> omega

/-- At rows zero and twelve of a gate the vertical flow is the original sign for `x < c`
and zero elsewhere. -/
theorem gate_boundary (c : ℕ) (g : Gate) (a : ℕ → Bool) (x : ℕ)
    (hr : r = 0 ∨ r = 12) : gateV c g a x r = if x < c then spin (a x) else 0 := by
  rcases hr with rfl | rfl <;> simp [gateV, tapV] <;> split_ifs <;> simp_all

/-- The active literal is within bounds in every row of a fitting gate. -/
theorem FitsGate.active (hg : FitsGate c g) (r : ℕ) : (activeSlot g r).1 < c := by
  apply hg
  unfold activeSlot
  split_ifs <;> simp [names]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
