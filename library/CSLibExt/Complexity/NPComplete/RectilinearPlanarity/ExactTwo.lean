/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlassDefs

/-!
# Two positive signs among four

Encode a true literal by one and a false literal by minus one.
A zero sum requires exactly two true slots, counting repetitions.
Simultaneous complementation lets us fix a reference variable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

/-- A name and the polarity at which the variable satisfies this literal. -/
abbrev Lit := ℕ × Bool

/-- Four signed slots, with repetitions allowed. -/
abbrev Gate := Lit × Lit × Lit × Lit

/-- Sign of a literal under the given truth assignment. -/
def signal (a : ℕ → Bool) (l : Lit) := spin (a l.1 == l.2)

/-- The four signs have zero sum. -/
def Gate.holds (g : Gate) (a : ℕ → Bool) :=
  signal a g.1 + signal a g.2.1 + signal a g.2.2.1 + signal a g.2.2.2 = 0

/-- A common assignment makes every gate hold. -/
def Soluble (gs : List Gate) := ∃ a, ∀ g ∈ gs, Gate.holds g a

/-- Every signed slot has unit magnitude. -/
theorem signal_unit (a : ℕ → Bool) (l : Lit) : signal a l = 1 ∨ signal a l = -1 := by
  unfold signal spin
  split <;> simp

/-- Negating all variables negates each literal sign. -/
theorem signal_neg (a : ℕ → Bool) (l : Lit) :
    signal (fun x => !a x) l = -signal a l := by
  simp only [signal]
  cases a l.1 <;> cases l.2 <;> decide

/-- If the gates have a common solution, they have one assigning false
to name zero. -/
theorem Soluble.normalize {gs : List Gate} (h : Soluble gs) :
    ∃ a : ℕ → Bool, a 0 = false ∧ ∀ g ∈ gs, Gate.holds g a := by
  obtain ⟨a,h⟩ := h
  cases ha : a 0 with
  | false => exact ⟨a, ha, h⟩
  | true =>
    refine ⟨fun x => !a x, by simp [ha], fun g hg => ?_⟩
    have he := h g hg
    unfold Gate.holds at he ⊢
    simp only [signal_neg]
    omega

/-- Two balanced quadruples with one shared, oppositely signed bit
and a false reference can be completed exactly for a true disjunction. -/
theorem clause_table : ∀ a b c : Bool, (∃ t u v : Bool,
    spin a + spin b + spin t + spin u = 0 ∧
    spin (!t) + spin c + spin false + spin v = 0) ↔
    a = true ∨ b = true ∨ c = true := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
